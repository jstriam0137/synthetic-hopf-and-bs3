{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarConeColumns where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.DirectProduct using (AbDirProd)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology using (Fits; canonical)
import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex as Blocks
import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology as Coh
import HopfInvariantOne.Algebra.ColoredBlockComparisonCone as Cone

-- Package one entire positive-count component, including every
-- length-r positive tuple, as the actual associated-graded cone.
module At (A : Type₀) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd))
  (m r : ℕ) where
  open AbGroupStr (V .snd) using (0g; _+_; +IdL; +IdR; +Assoc; +Comm)
  module B = Blocks.At V twice
  module C = Coh.At V twice
  Functions = ΠAbGroup {X = Cell m (suc r)} (λ _ → V)
  Pair = AbDirProd Functions V
  Column = ΠAbGroup {X = Vec.Vec A r} (λ _ → Pair)
  module P = AbGroupStr (Pair .snd)
  module Col = AbGroupStr (Column .snd)

  column-d : Column .fst → Column .fst
  column-d z as = (λ x → B.δ (z as .fst) x + C.constant (z as .snd) x) , 0g
  private
    c-add : ∀ {n k} v w (x : Cell n k) → C.constant (v + w) x ≡ C.constant v x + C.constant w x
    c-add v w no-colors = refl
    c-add v w (skip x) = c-add v w x
    c-add v w (end x) = c-add v w x
    c-add v w (more x) = sym (+IdL 0g)
    shuffle : ∀ w x y z → (w + x) + (y + z) ≡ (w + y) + (x + z)
    shuffle w x y z = sym (+Assoc _ _ _) ∙ cong (w +_) (+Assoc _ _ _ ∙ cong (_+ z) (+Comm x y) ∙ sym (+Assoc _ _ _)) ∙ +Assoc _ _ _

  differential : AbGroupHom Column Column
  differential .fst = column-d
  differential .snd = makeIsGroupHom λ v w → funExt λ as →
    ΣPathP (funExt (λ x → cong₂ _+_ (B.δ-add (v as .fst) (w as .fst) x) (c-add (v as .snd) (w as .snd) x)
      ∙ shuffle _ _ _ _) , sym (+IdL 0g))

  column-twice : ∀ z → z Col.+ z ≡ Col.0g
  column-twice z = funExt λ as → ΣPathP (funExt (λ x → twice (z as .fst x)) , twice (z as .snd))

  module Feasible (p : Fits m (suc r)) where
    module Q = Cone.At V twice p
    contraction : Column .fst → Column .fst
    contraction z as = Q.homotopy (z as)
    contract-column : ∀ z → column-d (contraction z) Col.+ contraction (column-d z) ≡ z
    contract-column z = funExt (λ as → Q.contract-cone (z as))
    primitive-column : ∀ z → column-d z ≡ Col.0g → Σ[ y ∈ Column .fst ] column-d y ≡ z
    primitive-column z cycle = contraction z , (sym (Col.+IdR _)
      ∙ cong (column-d (contraction z) Col.+_) (sym hzero ∙ sym (cong contraction cycle))
      ∙ contract-column z)
      where
      hzero : contraction Col.0g ≡ Col.0g
      hzero = funExt λ as → ΣPathP (funExt B.zero-H , refl)
