lake build jsonSuite
if [[ -z ${WEBLIB_JSON_SUITE:-} ]]; then
  echo "JSONTestSuite skipped. Set WEBLIB_JSON_SUITE to the test_parsing directory."
  exit 77
fi
ulimit -s 262144
.lake/build/bin/jsonSuite "$WEBLIB_JSON_SUITE"
