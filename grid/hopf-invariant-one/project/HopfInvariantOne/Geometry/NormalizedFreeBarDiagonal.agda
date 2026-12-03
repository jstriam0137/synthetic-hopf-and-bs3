{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NormalizedFreeBarDiagonal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; discreteℕ)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_; inducedHom⨂)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom; makeIsGroupHom; GroupHom≡)
import HopfInvariantOne.Algebra.BarCutDegreePartitions as Part
import HopfInvariantOne.Algebra.PairedTensorEvaluation as Pair
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Free
import HopfInvariantOne.Geometry.ActualBarAxisHomomorphism as Ext
import HopfInvariantOne.Geometry.NormalizedBarAxisTail as Head
import HopfInvariantOne.Geometry.StableOperationGradedProduct as O
import HopfInvariantOne.Geometry.StableOperationCartanCoproduct as C
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as Native
import HopfInvariantOne.Geometry.NormalizedBarWordCut as Words

module In (range : G.Cutoffs) where
  private module B = Free.In range using (B; free-leading; positive-leading; unit-leading)
  module Row (r g k : ℕ) where
    private module N = Native.At range r using (Y; eval; module In)
    action : AbGroupHom (O.Operations k) (HomAbGroup (N.Y g) (N.Y (g + k)))
    action = N.In.action g k , makeIsGroupHom λ u v → GroupHom≡ (funExt λ x → IsGroupHom.pres· (N.eval g k x .snd) u v)
  module Component (p q : ℕ) (unit-cut : Words.In.Cuts range p q) (i j : ℕ) where
    n = p + q
    d = i + j
    H = B.free-leading i p ⨂ B.free-leading j q
    private
      module Extend = Ext.In.At range (suc n) d H (Ext.In.Tensor.two range p i (B.free-leading j q)) using (module A; module On)
      bare : (g h : ℕ) → AbGroupHom (B.B (g + h) n) (B.free-leading g p ⨂ B.free-leading h q)
      bare g h = compGroupHom (unit-cut g h) (inducedHom⨂ (B.unit-leading g p) idGroupHom)
    module Word (v : Extend.A.I) where
      private module W = Head.At range n d v using (e; t; degree; tail; leading)
      module Piece (s : Part.Split i) (u : Part.Split j) where
        private
          c = s .fst
          k = u .fst
          g = s .snd .fst
          h = u .snd .fst
          module D = Part.At {e = W.e} {t = W.t} W.degree s u using (remainder)
          module M = Pair.At (O.Operations c) (O.Operations k) (B.free-leading g p) (B.free-leading h q)
            (B.free-leading (g + c) p) (B.free-leading (h + k) q) (Row.action p g c) (Row.action q h k) using (pair)
        matching : W.e ≡ c + k → H .fst
        matching ok = subst (λ r → (B.free-leading i p ⨂ B.free-leading r q) .fst) (+-comm h k ∙ u .snd .snd)
          (subst (λ l → (B.free-leading l p ⨂ B.free-leading (h + k) q) .fst) (+-comm g c ∙ s .snd .snd)
          (M.pair .fst (C.At.coproduct c k .fst (subst (λ a → O.Operations a .fst) ok W.leading)
            ⊗ bare g h .fst (subst (λ t → B.B t n .fst) (D.remainder ok) W.tail))))
        value : H .fst
        value with discreteℕ W.e (c + k)
        ... | yes ok = matching ok
        ... | no _ = AbGroupStr.0g (H .snd)
      value = Part.sum H i (λ s → Part.sum H j (Piece.value s))
    private
      module E = Extend.On Word.value using (hom; computes)
      unit-part : AbGroupHom (B.free-leading d n) (B.B d n)
      unit-part = fst , makeIsGroupHom (λ _ _ → refl)
      positive-part : AbGroupHom (B.free-leading d n) (B.B d (suc n))
      positive-part = snd , makeIsGroupHom (λ _ _ → refl)
    diagonal : AbGroupHom (B.free-leading d n) H
    diagonal = addGroupHom (B.free-leading d n) H (compGroupHom unit-part (bare i j)) (compGroupHom positive-part E.hom)
    on-unit : (x : B.B d n .fst) → diagonal .fst (B.unit-leading d n .fst x) ≡ bare i j .fst x
    on-unit x = cong (AbGroupStr._+_ (H .snd) _) (IsGroupHom.pres1 (E.hom .snd)) ∙ AbGroupStr.+IdR (H .snd) _
    on-positive : (v : Extend.A.I) → diagonal .fst (B.positive-leading d n .fst (Extend.A.axis v)) ≡ Word.value v
    on-positive v = cong₂ (AbGroupStr._+_ (H .snd)) (IsGroupHom.pres1 (bare i j .snd)) (E.computes v) ∙ AbGroupStr.+IdL (H .snd) _
