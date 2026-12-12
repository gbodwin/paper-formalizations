# A path mass bound for clipped thinning

For nonnegative weights q on a set of arcs, any subset with at most n
arcs and total at least one certifies clipped mass at least 1/n at
threshold 2/n. The pointwise inequality is

    q*min(t,q) ≥ t*q - t^2/4.

Apply this to a surviving threshold path after paying for the heavy
arcs and restricting to retained demand paths. At the original total
weight W and exact original factor a, with n at least two and positive
horizon multiplier m, it suffices at W at least one that

    W*n ≤ 2*(a-1)*(a*m).

The budget excess after reweighting is at most W/(a*m). The clipped
mass bound restores the original budget within factor 5*a on the
reweighted corridor. Every slot of the lifted family cuts the original
demands, with marginal allowance 40*a*w_e at the original horizon.
If no retained threshold demand has a path, adding the paid arcs
already meets the demands, including the subunit case.

The sufficient inequality depends on n, W, a and m. It places no
bound on the number of arcs or a computed corridor statistic. This
is a mathematical existence result. The unrestricted guarantee
outside the stated inequality and the other verified sufficient
conditions remains open.
