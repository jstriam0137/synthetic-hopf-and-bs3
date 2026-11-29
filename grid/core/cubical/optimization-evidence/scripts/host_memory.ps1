param([Parameter(Mandatory)][string]$RunDirectory,[switch]$ComparisonSuite)
$ErrorActionPreference='Stop'
$stat=Join-Path $RunDirectory 'state.json'
$file=Join-Path $RunDirectory 'windows-memory.csv'
if (Test-Path -LiteralPath $file) { throw 'This run already has a Windows host sample file.' }
'utc,visible_ram_kib,free_ram_kib,virtual_total_kib,virtual_free_kib,pagefile_total_kib,pagefile_free_kib' | Set-Content -Encoding ascii -LiteralPath $file
do {
    $os=Get-CimInstance Win32_OperatingSystem -Property TotalVisibleMemorySize,FreePhysicalMemory,TotalVirtualMemorySize,FreeVirtualMemory,SizeStoredInPagingFiles,FreeSpaceInPagingFiles
    '{0},{1},{2},{3},{4},{5},{6}' -f ([DateTime]::UtcNow.ToString('o')),$os.TotalVisibleMemorySize,$os.FreePhysicalMemory,$os.TotalVirtualMemorySize,$os.FreeVirtualMemory,$os.SizeStoredInPagingFiles,$os.FreeSpaceInPagingFiles | Add-Content -Encoding ascii -LiteralPath $file
    Start-Sleep -Seconds 10
    $row=Get-Content -Raw -LiteralPath $stat | ConvertFrom-Json
} while ($row.status -eq 'running' -or ($ComparisonSuite -and $row.status -in @('waiting for current source-only four-case run','checking comparison clients')))
