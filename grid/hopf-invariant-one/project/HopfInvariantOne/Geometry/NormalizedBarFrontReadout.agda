{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NormalizedBarFrontReadout where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Bool using (false; _and_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_; inducedHom⨂; ⊗AnnihilR)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom; trivGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.GradedAbelianTransport as Grade
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorBigradedMultiplication as Cup
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as B
import HopfInvariantOne.Geometry.GradedActualBarCup as E
import HopfInvariantOne.Geometry.FreeBarCupEvaluation as Eval
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.StableReducedOperationUnit as Unit
import HopfInvariantOne.Geometry.StableOperationCartanCoproduct as C
import HopfInvariantOne.Geometry.StableCartanCoproductCounits as Counit
import HopfInvariantOne.Geometry.NormalizedBarFrontLetter as Front
import HopfInvariantOne.Geometry.NormalizedCartanLeadingEvaluation as Norm

module In (range : G.Cutoffs) where
  private module F = Bar.In range using (B; free-leading; unit-leading)
  module Read (p q t u : ℕ) (α : BG.N t p .fst) (β : BG.N u q .fst) where
    private
      module L = Norm.In.Row range p using (project)
      module R = Norm.In.Row range q using (project)
      module P = E.In.Pair range p q t u using (coefficient)
    read : AbGroupHom (F.free-leading t p ⨂ F.free-leading u q) Scalars
    read = compGroupHom (inducedHom⨂ (L.project t) (R.project u))
      (P.coefficient (Cup.product t u p q α β .fst .fst))
    pure : (x : F.free-leading t p .fst) (y : F.free-leading u q .fst) → read .fst (x ⊗ y)
      ≡ (Eval.In.Term.E.chart range p t .fst .fst α .fst .fst x and Eval.In.Term.E.chart range q u .fst .fst β .fst .fst y)
    pure = Eval.In.Product.on-leading range p q t u α β
  module At (p q g h : ℕ) (x : F.B g p .fst) (z : F.free-leading h q .fst) (i : ℕ) where
    private
      module S = Front.In.Step range p q g h x z using (reduced-prefix; module InDegree)
      module D = S.InDegree i 0 using (with-unit-leading; letter; cut)
      module R = B.At range q using (Y; eval; tag; cast; extract; unit)
      change : AbGroupHom (R.Y (h + 0)) (R.Y h)
      change = Grade.At.hom R.Y (+-zero h)
    kept : AbGroupHom (Op.Operations (i + 0)) (F.free-leading (i + g) (suc p) ⨂ F.free-leading h q)
    kept = compGroupHom D.with-unit-leading (inducedHom⨂ idGroupHom change)
    surviving : (a : Op.Operations (i + 0) .fst) → kept .fst a ≡
      F.unit-leading (i + g) (suc p) .fst (S.reduced-prefix i .fst (subst (λ t → Op.Operations t .fst) (+-zero i) a)) ⊗ z
    surviving a = cong (λ v → inducedHom⨂ idGroupHom change .fst
      (inducedHom⨂ (F.unit-leading (i + g) (suc p)) idGroupHom .fst (D.letter .fst v))) (Counit.At.right i a)
      ∙ cong (_⊗_ {AGr = F.free-leading (i + g) (suc p)} {BGr = R.Y h} _) (R.extract (sym (R.cast (+-zero h) (R.eval h 0 z .fst Unit.unit)) ∙ R.unit (R.tag h z)))
    module Forms (α : BG.N (i + g) (suc p) .fst) (β : BG.N h q .fst) where
      private module K = Read (suc p) q (i + g) h α β using (read; pure)
      computes : (a : Op.Operations (i + 0) .fst) → K.read .fst (kept .fst a) ≡
        (Eval.In.Term.E.chart range (suc p) (i + g) .fst .fst α .fst .fst
          (F.unit-leading (i + g) (suc p) .fst (S.reduced-prefix i .fst (subst (λ t → Op.Operations t .fst) (+-zero i) a)))
        and Eval.In.Term.E.chart range q h .fst .fst β .fst .fst z)
      computes a = cong (K.read .fst) (surviving a) ∙ K.pure _ z
  module Discard (p q g h i j : ℕ) (x : F.B g p .fst) (z : F.free-leading h q .fst) where
    private
      module S = Front.In.Step range p q g h x z using (reduced-prefix; module InDegree)
      module D = S.InDegree i (suc j) using (letter; cut; with-unit-leading)
      module L = Norm.In.Row range (suc p) using (project)
      module R = Norm.In.Row range q using (project; positive)
      left = F.unit-leading (i + g) (suc p)
      projection = inducedHom⨂ (L.project (i + g)) (R.project (h + suc j))
      on-pair = compGroupHom D.letter (compGroupHom (inducedHom⨂ left idGroupHom) projection)
    vanishes : (a : Op.Operations (i + suc j) .fst) → projection .fst (D.with-unit-leading .fst a)
      ≡ AbGroupStr.0g ((F.B (i + g) (suc p) ⨂ F.B (h + suc j) q) .snd)
    vanishes a = Tensor.hom-ext on-pair trivGroupHom
      (λ u v → cong (_⊗_ {AGr = F.B (i + g) (suc p)} {BGr = F.B (h + suc j) q} (L.project (i + g) .fst (left .fst (S.reduced-prefix i .fst u))))
        (R.positive h j v z) ∙ ⊗AnnihilR _) (C.At.coproduct i (suc j) .fst a)
    module Forms (α : BG.N (i + g) (suc p) .fst) (β : BG.N (h + suc j) q .fst) where
      private
        module K = Read (suc p) q (i + g) (h + suc j) α β using (read)
        module P = E.In.Pair range (suc p) q (i + g) (h + suc j) using (coefficient)
        form = P.coefficient (Cup.product (i + g) (h + suc j) (suc p) q α β .fst .fst)
      computes : (a : Op.Operations (i + suc j) .fst) → K.read .fst (D.with-unit-leading .fst a) ≡ false
      computes a = cong (form .fst) (vanishes a) ∙ IsGroupHom.pres1 (form .snd)
