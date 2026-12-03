{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NormalizedBarWordCut where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; discreteℕ)
open import Cubical.Data.Bool using (true)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_; ⊗DistR+⊗; ⊗DistL+⊗; ⊗AnnihilL; inducedHom⨂)
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as Free
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; trivGroupHom; idGroupHom)
import HopfInvariantOne.Algebra.BarCutDegreePartitions as Part
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Ax
import HopfInvariantOne.Geometry.ActualBarAxisHomomorphism as Ext
import HopfInvariantOne.Geometry.StableCoefficientBasisTest as Basis
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.NormalizedBarFrontTensorStep as Letter
import HopfInvariantOne.Geometry.NormalizedBarAxisTail as Head

module In (range : G.Cutoffs) where
  private
    module B = Bar.In range using (B; free-leading; unit-leading)
    module Zero = G.In.At range 0 0 using (module Sum)
    empty-word : B.B 0 0 .fst
    empty-word = Zero.Sum.basis ((λ ()) , refl) .fst true
  Output : ℕ → ℕ → ℕ → ℕ → AbGroup ℓ-zero
  Output p q i j = B.B i p ⨂ B.free-leading j q
  Cuts : (p q : ℕ) → Type₀
  Cuts p q = (i j : ℕ) → AbGroupHom (B.B (i + j) (p + q)) (Output p q i j)
  module Advance (p q : ℕ) (prior : Cuts p q) (i j : ℕ) where
    private
      n = p + q
      d = i + j
      H = Output (suc p) q i j
      left-two : (x : B.B i (suc p) .fst) → AbGroupStr._+_ (B.B i (suc p) .snd) x x ≡ AbGroupStr.0g (B.B i (suc p) .snd)
      left-two x = cong fst (Free.Bar.two range (suc p) i (B.unit-leading i (suc p) .fst x))
      two : (x : H .fst) → AbGroupStr._+_ (H .snd) x x ≡ AbGroupStr.0g (H .snd)
      two = Tensor.hom-ext (addGroupHom H H idGroupHom idGroupHom) trivGroupHom
        (λ x y → sym (⊗DistL+⊗ x x y) ∙ cong (λ z → _⊗_ {AGr = B.B i (suc p)} {BGr = B.free-leading j q} z y) (left-two x) ∙ ⊗AnnihilL y)
      module E = Ext.In.At range (suc n) d H two using (module A; module On)
    module Word (v : E.A.I) where
      private module W = Head.At range n d v using (e; t; degree; tail; leading)
      module Piece (s : Part.Split i) (u : Part.Split j) where
        private
          c = s .fst
          k = u .fst
          g = s .snd .fst
          h = u .snd .fst
          module D = Part.At {e = W.e} {t = W.t} W.degree s u using (remainder)
          module L = Letter.At.Component range p q g h c k using (after)
        on-match : W.e ≡ c + k → H .fst
        on-match ok = subst (λ r → Output (suc p) q i r .fst) (+-comm h k ∙ u .snd .snd)
          (subst (λ l → Output (suc p) q l (h + k) .fst) (s .snd .snd)
          (L.after (subst (λ l → Op.Operations l .fst) ok W.leading) .fst
            (prior g h .fst (subst (λ l → B.B l n .fst) (D.remainder ok) W.tail))))
        value : H .fst
        value with discreteℕ W.e (c + k)
        ... | yes ok = on-match ok
        ... | no _ = AbGroupStr.0g (H .snd)
      value : H .fst
      value = Part.sum H i (λ s → Part.sum H j (Piece.value s))
    private module U = E.On Word.value using (hom; computes)
    hom = U.hom
    on-word : (v : E.A.I) → hom .fst (E.A.axis v) ≡ Word.value v
    on-word = U.computes
  -- The zeroth cut and four successive front rows cover the three Wang
  -- bidegrees and their two incoming differential terms.
  abstract
    start : (q : ℕ) → Cuts 0 q
    start q zero j = compGroupHom (B.unit-leading j q) ((empty-word ⊗_) , makeIsGroupHom (⊗DistR+⊗ {AGr = B.B 0 0} {BGr = B.free-leading j q} empty-word))
    start q (suc i) j = trivGroupHom
    start-positive : (q i j : ℕ) → start q (suc i) j ≡ trivGroupHom
    start-positive q i j = refl
    start-unit : (q j : ℕ) (z : B.B j q .fst) → start q zero j .fst z ≡ empty-word ⊗ B.unit-leading j q .fst z
    start-unit q j z = refl
  module Depth (q : ℕ) where
    abstract
      first : Cuts 1 q
      first i j = Advance.hom 0 q (start q) i j
      second : Cuts 2 q
      second i j = Advance.hom 1 q first i j
      third : Cuts 3 q
      third i j = Advance.hom 2 q second i j
      fourth : Cuts 4 q
      fourth i j = Advance.hom 3 q third i j
      first-step : (i j : ℕ) → first i j ≡ Advance.hom 0 q (start q) i j
      first-step i j = refl
      second-step : (i j : ℕ) → second i j ≡ Advance.hom 1 q first i j
      second-step i j = refl
      third-step : (i j : ℕ) → third i j ≡ Advance.hom 2 q second i j
      third-step i j = refl
      fourth-step : (i j : ℕ) → fourth i j ≡ Advance.hom 3 q third i j
      fourth-step i j = refl
