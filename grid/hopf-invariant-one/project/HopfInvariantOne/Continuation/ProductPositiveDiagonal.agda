{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductPositiveDiagonal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; discreteℕ; snotz)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; trivGroupHom; compGroupHom; makeIsGroupHom)
import HopfInvariantOne.Algebra.BarCutDegreePartitions as Part
import HopfInvariantOne.Algebra.PairedTensorEvaluation as Pair
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedActualBarCup as Axes
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as Act
import HopfInvariantOne.Geometry.NormalizedBarAxisTail as Head
import HopfInvariantOne.Geometry.NormalizedBarWordCut as Cut
import HopfInvariantOne.Geometry.NormalizedCartanLeadingEvaluation as Norm
import HopfInvariantOne.Geometry.NormalizedFreeBarDiagonal as Free
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Continuation.ProductPartition as P

module In (range : G.Cutoffs) (p q : ℕ) where
  private
    module B = Bar.In range using (B; free-leading; unit-leading; positive-leading)
    module L = Norm.In.Row range p using (project; positive)
    module R = Norm.In.Row range q using (project; positive)
    F N : ℕ → ℕ → AbGroup ℓ-zero
    F g h = B.free-leading g p ⨂ B.free-leading h q
    N g h = B.B g p ⨂ B.B h q
    π : (g h : ℕ) → AbGroupHom (F g h) (N g h)
    π g h = inducedHom⨂ (L.project g) (R.project h)

  module Action (g h c k : ℕ) where
    private
      U = B.free-leading (g + c) p
      V = B.free-leading (h + k) q
      Coeff = Op.Operations c ⨂ Op.Operations k
      Tail = F g h
      module D = Pair.At (Op.Operations c) (Op.Operations k) (B.free-leading g p) (B.free-leading h q)
        U V (Free.In.Row.action range p g c) (Free.In.Row.action range q h k)
      H = N (g + c) (h + k)
      f = compGroupHom D.pair (π (g + c) (h + k))
      pure-zero : (e : ℕ) (u : Op.Operations c .fst) (v : Op.Operations k .fst)
        (x : B.free-leading g p .fst) (y : B.free-leading h q .fst) → suc e ≡ c + k
        → f .fst ((u ⊗ v) ⊗ (x ⊗ y)) ≡ AbGroupStr.0g (H .snd)
      pure-zero e u v x y eq = test c k e eq u v
        where
        test : (a b e : ℕ) → suc e ≡ a + b → (u : Op.Operations a .fst) (v : Op.Operations b .fst)
          → _⊗_ {AGr = B.B (g + a) p} {BGr = B.B (h + b) q}
              (L.project (g + a) .fst (Act.At.eval range p g a x .fst u))
              (R.project (h + b) .fst (Act.At.eval range q h b y .fst v))
            ≡ AbGroupStr.0g (N (g + a) (h + b) .snd)
        test zero zero e eq u v = Empty.rec (snotz eq)
        test zero (suc b) e eq u v =
          cong (_⊗_ {AGr = B.B (g + 0) p} {BGr = B.B (h + suc b) q} _) (R.positive h b v y)
          ∙ ⊗AnnihilR _
        test (suc a) b e eq u v =
          cong (λ z → _⊗_ {AGr = B.B (g + suc a) p} {BGr = B.B (h + b) q} z _) (L.positive g a u x)
          ∙ ⊗AnnihilL _

    kills : (e : ℕ) → suc e ≡ c + k → (a : Coeff .fst) (w : Tail .fst)
      → f .fst (a ⊗ w) ≡ AbGroupStr.0g (H .snd)
    kills e eq a w = Tensor.hom-ext
      (compGroupHom ((λ b → _⊗_ {AGr = Coeff} {BGr = Tail} b w) , makeIsGroupHom (λ u v → ⊗DistL+⊗ u v w)) f)
      trivGroupHom (λ u v → Tensor.hom-ext (compGroupHom
        ((_⊗_ {AGr = Coeff} {BGr = Tail} (u ⊗ v)) , makeIsGroupHom (⊗DistR+⊗ {AGr = Coeff} {BGr = Tail} (u ⊗ v))) f)
        trivGroupHom (λ x y → pure-zero e u v x y eq) w) a

  module Component (cut : Cut.In.Cuts range p q) (i j : ℕ) where
    private
      n = p + q
      d = i + j
      module D = Free.In.Component range p q cut i j
      module X = Axes.In.At range (suc n) d using (I; axis)
      module S = P.Sum (F i j) (N i j) (π i j)

    module On (v : X.I) where
      private
        module T = Head.At range n d v
        module W = D.Word v
        piece : (s : Part.Split i) (u : Part.Split j) → π i j .fst (W.Piece.value s u) ≡ AbGroupStr.0g (N i j .snd)
        piece (c , g , left) (k , h , right) with discreteℕ T.e (c + k)
        ... | no _ = IsGroupHom.pres1 (π i j .snd)
        ... | yes ok = P.regrade-zero (F i) (N i) (π i) (+-comm h k ∙ right) _
          (P.regrade-zero (λ l → F l (h + k)) (λ l → N l (h + k)) (λ l → π l (h + k))
           (+-comm g c ∙ left) _ (Action.kills g h c k _ ok _ _))

      positive-axis : π i j .fst (D.diagonal .fst (B.positive-leading d n .fst (X.axis v))) ≡ AbGroupStr.0g (N i j .snd)
      positive-axis = cong (π i j .fst) (D.on-positive v) ∙ S.sum-zero i _ (λ s → S.sum-zero j _ (piece s))

    private
      source = B.free-leading d n
      target = N i j
      projected = compGroupHom D.diagonal (π i j)
      plus = B.positive-leading d n
      unit = B.unit-leading d n
      pos = compGroupHom plus projected
      no-positive : pos ≡ trivGroupHom
      no-positive = Words.Total.Into.separates range (suc n) d target pos trivGroupHom
        (λ prof w → On.positive-axis (prof , w))
      reduced = compGroupHom (cut i j) (inducedHom⨂ idGroupHom (R.project j))

    -- On arbitrary free bar chains the normalized diagonal factors
    -- through projection to the unit-leading part of its source.
    factors : (w : source .fst) → projected .fst w ≡ reduced .fst (w .fst)
    factors (x , y) =
      cong (projected .fst) (sym split)
      ∙ IsGroupHom.pres· (projected .snd) (unit .fst x) (plus .fst y)
      ∙ cong₂ (AbGroupStr._+_ (target .snd))
          (cong (π i j .fst) (D.on-unit x)
           ∙ Tensor.hom-ext
             (compGroupHom (inducedHom⨂ unit-left idGroupHom) (π i j))
             (inducedHom⨂ idGroupHom (R.project j)) (λ _ _ → refl) (cut i j .fst x))
          (cong (λ f → f .fst y) no-positive)
      ∙ AbGroupStr.+IdR (target .snd) _
      where
      unit-left = B.unit-leading i p
      split : AbGroupStr._+_ (source .snd) (unit .fst x) (plus .fst y) ≡ (x , y)
      split t = AbGroupStr.+IdR (B.B d n .snd) x t , AbGroupStr.+IdL (B.B d (suc n) .snd) y t
