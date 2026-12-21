{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesMuLift where

-- ν′₃ · E³(η₃μ₄) dies under stabilization but has nonzero first
-- James invariant, namely E²(η₃η₄μ₅).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isMono; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import TenthSuspensions using (A)
open import ThreeImage using (bottom)
open import EtaTwoFibre using (rise)
open import SevenFibreHopf using (module Adj)
open import SuspensionComposition using (iterate; raise; module Post)
open import ThirdJamesMark using (module L)
open import PrimaryFactor using (d; equation)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Foundations.Pointed using (∘∙-assoc; const∙)
open import MuClassification using (Candidate)
open import StableStems.Vanishing using (fourth-stem)
import ThirdJamesMark
import JamesTest
import EtaTwoStable as Eta
import ElevenOrderEight
open IsGroupHom
open S using (∣_∣₂)

q : Candidate → π' 16 (S₊∙ 5)
q c = fst (iterate 13 2 2) (Eta.At.z c)

abstract
  twice : (c : Candidate) → Period 2 (π'Gr 15 (S₊∙ 5)) (q c)
  twice c = send {n = 2} (iterate 13 2 2) (Eta.At.z c) (Eta.At.twice c)

  live : (c : Candidate) → ¬ (q c ≡ 1π' 16)
  live c p = ElevenOrderEight.nonzero (sym (Eta.At.marked c)
    ∙ cong (fst (iterate 15 4 8)) p ∙ pres1 (snd (iterate 15 4 8)))

private
  module Over (a : S₊∙ 6 →∙ S₊∙ 3) (c : Candidate) where
    u = Candidate.μ₃ c
    g = raise 11 1 1 (HopfMap ∘∙ u)
    x = ∣ a ∘∙ raise 12 2 3 g ∣₂
    f = a ∘∙ raise 2 1 4 HopfMap
    t = raise 11 2 4 u
    abstract
      factor : x ≡ ∣ f ∘∙ t ∣₂
      factor = cong (fst (π'∘∙Hom 15 a)) (Post.natural 11 2 1 HopfMap 4 ∣ u ∣₂)
        ∙ cong ∣_∣₂ (sym (∘∙-assoc a (raise 2 1 4 HopfMap) t))

      stable : isInKer (iterate 15 2 12) x
      stable = cong (fst (iterate 18 5 9)) (cong (fst (iterate 15 2 3)) factor
        ∙ Post.natural 15 6 2 f 3 ∣ t ∣₂
        ∙ cong (S.map (_∘∙ raise 15 6 3 t))
            (isContr→isProp (fourth-stem 0) ∣ raise 6 2 3 f ∣₂ (1π' 10))
        ∙ cong ∣_∣₂ (Cubical.Foundations.Pointed.constantPointed≡ (const∙ (S₊∙ 10) (S₊∙ 6) ∘∙ raise 15 6 3 t) refl))
        ∙ pres1 (snd (iterate 18 5 9))

module At (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module Mark (a : S₊∙ 6 →∙ S₊∙ 3) (e : ∣ a ∣₂ ≡ d) (c : Candidate) where
    open Over a c
    abstract
      formula : fst (L.H h 14) x ≡ q c
      formula = L.Right.natural 14 4 (raise 12 2 2 g) h ∣ a ∣₂
        ∙ cong (S.map (_∘∙ raise 12 2 3 g)) (cong (fst (L.H h 4)) e
          ∙ ThirdJamesMark.On.mark h p d equation)
        ∙ sym (Post.natural 12 2 1 HopfMap 3 ∣ g ∣₂)

  Witness : Candidate → Type₀
  Witness c = T.∥ Σ[ x ∈ π' 16 (S₊∙ 3) ] (fst (L.H h 14) x ≡ q c) × isInKer (iterate 15 2 12) x ∥₁

  abstract
    realize : (c : Candidate) → Witness c
    realize c = S.elim {B = λ v → v ≡ d → Witness c}
      (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
      (λ a e → T.∣ Over.x a c , Mark.formula a e c , Over.stable a c ∣₁) d refl
