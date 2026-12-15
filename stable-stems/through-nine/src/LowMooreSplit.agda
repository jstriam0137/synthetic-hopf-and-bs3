{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowMooreSplit where

-- Turn an ordered pair of distinct involutions into compatible charts.
-- Keeping the group argument abstract avoids evaluating the sphere maps.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound)
open import NineGeometric using (A; target)
open import NineJamesCases using (SplitCharts; charts; module Charts)
open import NineJamesFour using (K)
open import LowMooreMu using (Candidate; module Candidate)
open import LowClassification using (eleven-two)
import NineJamesFour as Four
import NineGeometric as Geo
import NineGeometricKernel as Kernel
import NineCellExponent
import NineJamesBound
import JamesTest
import StemSeven.RimRunJames as Pairs
import Cubical.Data.Empty as Empty
import MuValue

private
  e₁ e₂ : fst K
  e₁ = (1 , tt) , (0 , tt)
  e₂ = (0 , tt) , (1 , tt)

  module Generic (G : Group₀) (c : Comm G) (small : Bound 4 (fst G))
    (b x : fst G) (nb : ¬ (b ≡ GroupStr.1g (snd G))) (nx : ¬ (x ≡ GroupStr.1g (snd G)))
    (d : ¬ (x ≡ b)) (bb : pos 2 ℤ[ G ]· b ≡ GroupStr.1g (snd G))
    (xx : pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G)) where
    module L = Four.Mark.With.Binary G b c small nb bb x nx d xx
    abstract
      pair : Σ[ f ∈ GroupEquiv K G ] (fst (fst f) e₁ ≡ b) × (fst (fst f) e₂ ≡ x)
      pair = fst L.equivalence , snd L.equivalence , L.on-lift

Basis : fst A → Type₀
Basis x = Σ[ coordinates ∈ SplitCharts ] fst (fst (Charts.twelve-three coordinates)) e₂ ≡ x

Marked : Candidate → Type₀
Marked c = Basis ∣ Candidate.μ₃ c ∣₂

private
  abstract
    pack : (x : fst A) → (Σ[ f ∈ GroupEquiv K A ] (fst (fst f) e₁ ≡ Kernel.b) ×
      (fst (fst f) e₂ ≡ x)) → Basis x
    pack x (f , p , q) = charts {C = K} e₁ f p , q

    assemble : (x : fst A) → ¬ (x ≡ 1π' 12) → ¬ (x ≡ Kernel.b) →
      pos 2 ℤ[ A ]· x ≡ 1π' 12 → Basis x
    assemble x nx d xx = pack x (Generic.pair A (π'-comm 10 {A = S₊∙ 3})
      (NineJamesBound.bound 8 NineCellExponent.exponent) Kernel.b x Kernel.survives nx d Kernel.twice xx)

module On (c : Candidate) where
  private
    x = ∣ Candidate.μ₃ c ∣₂
    module For (h : JamesTest.James) (p : JamesTest.Agreement h) where
      open Geo.On h p using (H)
      open MuValue.On h p c using (detect)
      abstract
        live : ¬ (x ≡ 1π' 12)
        live r = detect (cong (fst H) r ∙ IsGroupHom.pres1 (snd H))

        distinct : ¬ (x ≡ Kernel.b)
        distinct r = detect (cong (fst H) r ∙ Kernel.On.killed h p (fst (fst eleven-two) (1 , tt)))

  abstract
    -- The choice of a James map has disappeared from the result.
    marked : Marked c
    marked = assemble x
      (λ r → T.rec Empty.isProp⊥ (λ { (h , p) → For.live h p r }) Pairs.extension)
      (λ r → T.rec Empty.isProp⊥ (λ { (h , p) → For.distinct h p r }) Pairs.extension)
      (Candidate.twice c)
