# Standalone Lean scripts don't inherit [leanOptions] from Lake.
# Mirror the non-default settings of the pinned toolchain here.
exec lean -DwarningAsError=true -Dlinter.redundantVisibility=true --run "$@"
