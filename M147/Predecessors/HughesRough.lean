module

public import Predecessors.HughesDefs
public import Predecessors.HughesRoughMu
public import Predecessors.HughesRoughCore

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/v1.0.0/src
Hughes v1.0.0，Apache-2.0，许可全文见 LICENSE。
本地改动为按依赖顺序合并并分节隔离作用域，仅保留 roughA 所需的审计节点。
Lean 4.36.0 兼容改动包括显式限定 ArithmeticFunction 引理、更新旧名称和精简冗余战术。
-/

-- 原模块 AuditRoughFinal
namespace AuditRoughFinal

/-- lem:rough in the form its two uses need, from Khale's and Ford's theorems only. -/
theorem roughA (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) : Rough.RoughABody :=
  AuditRO.n7 (AuditMS.n10 hk hf)

end AuditRoughFinal

#print axioms AuditRoughFinal.roughA
