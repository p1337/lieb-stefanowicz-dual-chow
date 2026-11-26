# Prior computation of the q=17 full-fibre thresholds

anon5376, “Check how many auxiliary families the witness needs,” math-replication-lab, commit 5f77dff536aeeb2032a7e972712e29fcd80f38cb, dated 25 November 2026 at 07:33:11 UTC (16:33:11 +09:00). Direct source links:

- https://github.com/anon5376/math-replication-lab/commit/5f77dff536aeeb2032a7e972712e29fcd80f38cb
- https://github.com/anon5376/math-replication-lab/blob/5f77dff536aeeb2032a7e972712e29fcd80f38cb/README.md#002--fewer-auxiliary-families-at-q17
- https://github.com/anon5376/math-replication-lab/blob/5f77dff536aeeb2032a7e972712e29fcd80f38cb/cfh.test.mjs#L20-L27

The author varied the retained label count m, selecting every associated block (b=m q^12), and reported the first negative discriminants for F at m=61,775 and for H at m=61,777. The pinned code reproduces the sign pattern H,F = (+,+), (+,−), (+,−), (−,−) at m=61,774 through 61,777. Thus the full-fibre parameter variation and the q=17 mixed H-real/F-nonreal examples are prior work. The separate smaller prime-power test in that commit uses the default m=q^4, and the retained-label scan tests signs of discriminants, without comparing the order of real roots. A scan for conditional interlacing, the scaling exponent and limiting boundaries, and an all-field existence theorem are not stated by this reference. This comparison establishes the scope of that particular source and makes no universal claim of priority.
