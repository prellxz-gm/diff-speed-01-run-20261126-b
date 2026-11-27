// A fast drop-in for makefun-diff 1.0.0: run(input) returns make.fun's own
// patch of { old, new }, two texts, as one JSON string, byte-identical to
// the reference.
//
// How it works (own implementation of the rule in the kit's RULES.txt):
//  1. Cut each text into lines on "\n" only (a "\r" stays part of its line;
//     a last line with no "\n" is a line too; the empty text has no lines).
//  2. Keep the longest common prefix of lines, then the longest common
//     suffix of what is left, comparing raw lines with ===.
//  3. Intern the middle lines of both texts into integer ids through one
//     shared Map, so equal lines share an id and every later comparison is
//     one int ===. A per-id flag records whether the value was seen in the
//     old middle (bit 1) and in the new middle (bit 2).
//  4. DISCARD every middle line whose value never occurs in the other
//     middle: such a line can never be kept in any edit script (keeping
//     needs its exact value on the other side), so it is a forced delete
//     (old side) or a forced insert (new side) in every script.
//  5. Run Myers's greedy search on the small remaining core of ids, with
//     every V row stored in one flat Int32Array trace (row d starts at
//     d*d, diagonal k sits at d*d + k + d) so the script can be walked back.
//     On diagonal k the furthest point is the deletion (one old line past
//     the (d-1)-point on k-1) or the insertion (one new line past the
//     (d-1)-point on k+1), whichever reaches further into the old text,
//     deletion on ties; no move past either text's end; no edge diagonal
//     pruned; every run of equal lines followed as far as it goes. The
//     first path to reach both ends wins.
//  6. Expand the core runs back to full middle runs by flushing the forced
//     gaps around each core line, then build the patch exactly like the
//     reference: header, hunks with 3 lines of context, runs at most 6 kept
//     lines apart sharing a hunk, deletions before insertions inside a
//     change run, and a "%" line after a final line with no newline.

const KEEP = 0;
const DEL = 1;
const INS = 2;

function splitLines(text) {
  const parts = text.split('\n');
  const lines = new Array(parts.length);
  const last = parts.length - 1;
  let n = 0;
  for (let i = 0; i < last; i++) lines[n++] = parts[i] + '\n';
  if (parts[last] !== '') lines[n++] = parts[last];
  lines.length = n;
  return lines;
}

// Faithful Myers on int-id arrays a[0..n), b[0..m). Returns runs
// [{ kind, count }] over the core sequences, with the reference's
// deletion tie-break, edge guards, and full-snake rule.
function coreDiff(a, b) {
  const n = a.length;
  const m = b.length;
  if (n === 0) return m === 0 ? [] : [{ kind: INS, count: m }];
  if (m === 0) return [{ kind: DEL, count: n }];

  // One flat trace: row d occupies trace[d*d .. d*d + 2d]; the entry for
  // diagonal k is trace[d*d + k + d] = furthest old-lines consumed x on
  // that diagonal after d edits plus its snake, or -1 when unreachable.
  let cap = 1024 * 1024;
  let trace = new Int32Array(cap);
  const at = (d, k) => d * d + k + d;

  let x = 0;
  while (x < n && x < m && a[x] === b[x]) x++;
  trace[0] = x;
  let D = -1;
  let kEnd = 0;
  if (x >= n && x >= m) {
    D = 0;
    kEnd = 0;
  }
  for (let d = 1; D < 0; d++) {
    if ((d + 1) * (d + 1) > cap) {
      let next = cap;
      while ((d + 1) * (d + 1) > next) next *= 2;
      const grown = new Int32Array(next);
      grown.set(trace);
      trace = grown;
      cap = next;
    }
    // Rolling read: row d-1's entry for diagonal k+1 is row d-1's entry for
    // diagonal (k+2)-1, so each entry is read once, carried in vPrev, and
    // both row indices advance by 2 per step. At k=-d there is no k-1 entry
    // (vPrev starts -1); at k=d no k+1 entry is read.
    const prev = (d - 1) * (d - 1);
    const cur = d * d;
    let vPrev = -1;
    let ridx = prev;
    let widx = cur;
    for (let k = -d; k <= d; k += 2) {
      // Deletion candidate: one old line past the carried (d-1)-point on k-1.
      const delX = vPrev >= 0 && vPrev < n ? vPrev + 1 : -1;
      // Insertion candidate: from diagonal k+1 at d-1 (one new line past it).
      const vIns = k < d ? trace[ridx] : -1;
      const insX = vIns >= 0 && vIns - (k + 1) < m ? vIns : -1;
      if (delX < 0 && insX < 0) {
        trace[widx] = -1;
        vPrev = vIns;
        ridx += 2;
        widx += 2;
        continue;
      }
      // Deletion wins ties, exactly like the reference.
      let xx = delX >= insX ? delX : insX;
      let yy = xx - k;
      while (xx < n && yy < m && a[xx] === b[yy]) {
        xx++;
        yy++;
      }
      trace[widx] = xx;
      if (xx >= n && yy >= m) {
        D = d;
        kEnd = k;
        break;
      }
      vPrev = vIns;
      ridx += 2;
      widx += 2;
    }
  }

  // Walk back from (n, m) at d = D, diagonal kEnd, re-deriving each step's
  // deletion/insertion choice with the same validity and tie-break rules.
  const rev = [];
  let cx = n;
  let cy = m;
  let ck = kEnd;
  for (let d = D; d >= 1; d--) {
    let delX = -1;
    let delPrev = -1;
    if (ck > -d) {
      delPrev = trace[at(d - 1, ck - 1)];
      if (delPrev >= 0 && delPrev < n) delX = delPrev + 1;
    }
    let insX = -1;
    let insPrev = -1;
    if (ck < d) {
      insPrev = trace[at(d - 1, ck + 1)];
      if (insPrev >= 0 && insPrev - (ck + 1) < m) insX = insPrev;
    }
    let stepX;
    let stepKind;
    let prevX;
    let prevK;
    if (delX >= insX) {
      stepX = delX;
      stepKind = DEL;
      prevX = delPrev;
      prevK = ck - 1;
    } else {
      stepX = insX;
      stepKind = INS;
      prevX = insPrev;
      prevK = ck + 1;
    }
    const keep = cx - stepX;
    if (keep > 0) rev.push([KEEP, keep]);
    rev.push([stepKind, 1]);
    cx = prevX;
    cy = prevX - prevK;
    ck = prevK;
  }
  if (cx > 0) rev.push([KEEP, cx]);

  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const [kind, count] = rev[i];
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}

// Expand core runs to full middle runs by flushing the forced gaps. The
// gaps between two kept lines are fixed by the core indices, and the patch
// builder prints deletions before insertions inside a change run, so the
// order of a flushed gap inside a change run cannot change the patch.
function unfold(coreRuns, coreOld, coreNew, nMid, mMid) {
  const runs = [];
  const push = (kind, count) => {
    if (count <= 0) return;
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  };
  let oi = 0;
  let ni = 0;
  let co = 0;
  let cn = 0;
  // Next unconsumed core line on each side; past the last core line the
  // gap runs to the end of the middle (all forced lines).
  const gapOld = () => (co < coreOld.length ? coreOld[co] : nMid) - oi;
  const gapNew = () => (cn < coreNew.length ? coreNew[cn] : mMid) - ni;
  for (const r of coreRuns) {
    if (r.kind === KEEP) {
      for (let j = 0; j < r.count; j++) {
        push(DEL, gapOld());
        push(INS, gapNew());
        push(KEEP, 1);
        oi = coreOld[co] + 1;
        ni = coreNew[cn] + 1;
        co++;
        cn++;
      }
    } else if (r.kind === DEL) {
      for (let j = 0; j < r.count; j++) {
        push(DEL, gapOld());
        push(INS, gapNew());
        push(DEL, 1);
        oi = coreOld[co] + 1;
        co++;
        // The flushed new gap is accounted for: move ni past it, since the
        // next core new line is not consumed by a deletion.
        ni = cn < coreNew.length ? coreNew[cn] : mMid;
      }
    } else {
      for (let j = 0; j < r.count; j++) {
        push(DEL, gapOld());
        push(INS, gapNew());
        push(INS, 1);
        ni = coreNew[cn] + 1;
        cn++;
        // Likewise, the flushed old gap is accounted for.
        oi = co < coreOld.length ? coreOld[co] : nMid;
      }
    }
  }
  push(DEL, nMid - oi);
  push(INS, mMid - ni);
  return runs;
}

function renderPatch(a, b, runs) {
  const n = a.length;
  const m = b.length;
  // Change runs: consecutive DEL/INS stretches between keeps.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DEL) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }
  // Hunks: change runs at most 6 kept lines apart share one hunk.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 6) h.push(c);
    else hunks.push([c]);
  }
  const out = [
    `makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`,
  ];
  const written = (op, line) =>
    line.endsWith('\n') ? op + line : op + line + '\n%\n';
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}

export function run(input) {
  if (
    input === null ||
    typeof input !== 'object' ||
    typeof input.old !== 'string' ||
    typeof input.new !== 'string'
  ) {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = splitLines(input.old);
  const b = splitLines(input.new);
  const n = a.length;
  const m = b.length;
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (
    suffix < n - prefix &&
    suffix < m - prefix &&
    a[n - 1 - suffix] === b[m - 1 - suffix]
  ) {
    suffix++;
  }
  const nMid = n - prefix - suffix;
  const mMid = m - prefix - suffix;
  if (nMid === 0 && mMid === 0) {
    return `makefun-diff/1 old=${n} new=${m} hunks=0 deleted=0 inserted=0\n`;
  }
  // Intern middle lines; flags bit 1 = seen in old middle, bit 2 = new.
  const map = new Map();
  const flags = [];
  const oldIds = new Int32Array(nMid);
  for (let i = 0; i < nMid; i++) {
    const line = a[prefix + i];
    let id = map.get(line);
    if (id === undefined) {
      id = map.size;
      map.set(line, id);
      flags.push(0);
    }
    flags[id] |= 1;
    oldIds[i] = id;
  }
  const newIds = new Int32Array(mMid);
  for (let i = 0; i < mMid; i++) {
    const line = b[prefix + i];
    let id = map.get(line);
    if (id === undefined) {
      id = map.size;
      map.set(line, id);
      flags.push(0);
    }
    flags[id] |= 2;
    newIds[i] = id;
  }
  // Discard: keep only lines whose value occurs on both sides.
  const coreOld = [];
  const coreNew = [];
  for (let i = 0; i < nMid; i++) {
    if (flags[oldIds[i]] & 2) coreOld.push(i);
  }
  for (let i = 0; i < mMid; i++) {
    if (flags[newIds[i]] & 1) coreNew.push(i);
  }
  const coreA = new Int32Array(coreOld.length);
  const coreB = new Int32Array(coreNew.length);
  for (let i = 0; i < coreOld.length; i++) coreA[i] = oldIds[coreOld[i]];
  for (let i = 0; i < coreNew.length; i++) coreB[i] = newIds[coreNew[i]];
  // Empty core: every middle line is forced, no Myers search is needed.
  const midRuns =
    coreOld.length === 0 && coreNew.length === 0
      ? [
          ...(nMid > 0 ? [{ kind: DEL, count: nMid }] : []),
          ...(mMid > 0 ? [{ kind: INS, count: mMid }] : []),
        ]
      : unfold(coreDiff(coreA, coreB), coreOld, coreNew, nMid, mMid);
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...midRuns);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });
  return renderPatch(a, b, runs);
}
