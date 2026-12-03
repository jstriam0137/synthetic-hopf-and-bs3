{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarPrefixEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-comm; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; ≤SumLeft; ≤SumRight; suc-≤-suc; isProp≤)
open import Cubical.Data.Bool using (true)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Free
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.FreeBarInteriorFacePrefix as Prefix
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.StableReducedOperationAction as Action
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Extend
import HopfInvariantOne.Geometry.BoundedBarExtensionParameters as Params
import HopfInvariantOne.Algebra.GradedAbelianTransport as Transport

module At (range : G.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (X : Pointed₀) where
  private module E = Extend.At range s k w ample X using (Values; H; module In)
  module In (values : E.Values) (a : ℕ) (θ : BasisWord (suc a)) where
    e = suc a
    private
      H : ℕ → AbGroup ℓ-zero
      H = λ l → coHomRedGr (suc l) ℤ/2 X
      bθ = Op.At.Sum.basis e θ .fst true
      module P (t : ℕ) = Prefix.At.Prefix.In range a θ s t using (profile; prefix)
      module B (t : ℕ) = G.In.At range s t using (module P; module Sum; lists; Bar)
      module Leading (t : ℕ) = Free.In range t using (positive-leading; unit-leading)
      module Eʳ (t : ℕ) (ok : e + t ≤ w) = E.In values (e + t) ok using (extension; on-positive-word; module Cell)
    module InDegree (t : ℕ) (ok : e + t ≤ w) where
      tail-fits : t ≤ w
      tail-fits = ≤-trans ≤SumRight ok
      stable : e < suc (k + t)
      stable = suc-≤-suc (≤-trans ≤SumLeft (≤-trans ok (≤-trans ample ≤SumLeft)))
      shift : (k + t) + e ≡ k + (e + t)
      shift = sym (+-assoc k t e) ∙ cong (k +_) (+-comm t e)
      operate : AbGroupHom (E.H t) (E.H (e + t))
      operate = compGroupHom (Action.At.On.action (k + t) e stable bθ X) (Transport.At.hom H shift)
      target : AbGroupHom (B.Bar t) (E.H (e + t))
      target = compGroupHom (P.prefix t) (compGroupHom (Leading.positive-leading (e + t) s) (Eʳ.extension t ok))
      expected : AbGroupHom (B.Bar t) (E.H (e + t))
      expected = compGroupHom (values t tail-fits) operate
    private
      label : (F.Fin s → ℕ) → Type₀
      label q = Words.Labels (G.In.slots range s q)
      degree : (F.Fin s → ℕ) → ℕ
      degree q = Weight.sumFin s (λ i → suc (q i))
      generated : (q : F.Fin s → ℕ) (t : ℕ) (p : degree q ≡ t) (ok : e + t ≤ w) (l : label q) →
        Eʳ.Cell.generator t ok (P.profile t (q , p)) (θ , l) ≡
        InDegree.expected t ok .fst (B.Sum.basis t (q , p) .fst (Words.axis (G.In.slots range s q) l))
      generated q t′ path = J (λ t p → (ok : e + t ≤ w) (l : label q) →
        Eʳ.Cell.generator t ok (P.profile t (q , p)) (θ , l) ≡
        InDegree.expected t ok .fst (B.Sum.basis t (q , p) .fst (Words.axis (G.In.slots range s q) l))) base path
        where
        t = degree q
        base : (ok : e + t ≤ w) (l : label q) →
          Eʳ.Cell.generator t ok (P.profile t (q , refl)) (θ , l) ≡
          InDegree.expected t ok .fst (B.Sum.basis t (q , refl) .fst (Words.axis (G.In.slots range s q) l))
        base ok l = cong₃ apply (isSetℕ _ _ Parameters.shifts Standard.shift) (isProp≤ Parameters.stable Standard.stable)
          (isProp≤ Parameters.fits Standard.tail-fits)
          where
          module Parameters = Params.Cell s k w ample (e + t) ok (P.profile t (q , refl)) using (fits; stable; shifts)
          module Standard = InDegree t ok using (shift; stable; tail-fits)
          z = B.Sum.basis t (q , refl) .fst (Words.axis (G.In.slots range s q) l)
          apply : (p : (k + t) + e ≡ k + (e + t)) → e < suc (k + t) → t ≤ w → E.H (e + t) .fst
          apply p stable fits = subst (λ n → coHomRed (suc n) ℤ/2 X) p
            (Action.At.On.action (k + t) e stable bθ X .fst (values t fits .fst z))
    abstract
      computes : (t : ℕ) (ok : e + t ≤ w) (z : B.Bar t .fst) → InDegree.target t ok .fst z ≡ InDegree.expected t ok .fst z
      computes t ok z = cong (λ h → h .fst z) (Words.Total.Into.separates range s t (E.H (e + t))
        (InDegree.target t ok) (InDegree.expected t ok) (λ q l → Eʳ.on-positive-word t ok (P.profile t q) (θ , l) ∙ generated (q .fst) t (q .snd) ok l))
