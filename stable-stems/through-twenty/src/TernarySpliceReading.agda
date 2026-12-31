{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernarySpliceReading where

-- The seventh and eleventh stem brackets in the extension square
-- are single-valued. In stem 11 the possible 2-torsion ambiguity
-- in the last nullhomotopy dies on composition with α₁.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import ThreeByThree using (send; Period)
open import SuspendedClasses using (pointed)
open import HigherStems.TodaNullVariation using (module SameLeftClass)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
open IsGroupHom
open S using (∣_∣₂)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.TwoPrimaryReadout using (multiply)
open import TernarySplice using (Letters; A; F; H; C; module High)
open import StableStems.Range using (module Stem)
import TodaCoset
import TodaTorsion

module At (u : Letters) where
  open Letters u
  module Middle = Toda.Bracket a (degree 15 3) b using (Candidate; Member)
  module Next (h : H) = Toda.Bracket (α 12) (degree 19 3) h

  First : fst A → Type₀
  First β = Σ[ v ∈ Middle.Candidate ] GroupStr._·_ (snd A) (pos 80 ℤ[ A ]· fst v) β ≡ 1π' 20

  Live : H → Type₀
  Live h = Σ[ w ∈ Next.Candidate h ] ¬ (fst w ≡ 1π' _)

  module With (four₁₆ : isContr (fst (π'Gr 19 (S₊∙ 16))))
    (four₁₃ : isContr (fst (π'Gr 16 (S₊∙ 13))))
    (four₁₇ : isContr (fst (π'Gr 20 (S₊∙ 17))))
    (two : (x : fst (π'Gr 27 (S₊∙ 20))) → Period 2 (π'Gr 27 (S₊∙ 20)) x) where
    private
      module J = TodaTorsion.For a (degree 15 3) b using (module C; module Shift)
      module Shift = J.Shift (isConnectedSubtr 3 11 (sphereConnected 13)) 3 (three 11) using (factor)
      module U = GroupStr (snd A)
      module V = GroupTheory A using (invInv; invUniqueR)
      module Read = J.C.Read idGroupHom
        (λ x → cong (fst J.C.pre) (isContr→isProp four₁₃ x _) ∙ pres1 (snd J.C.pre))
        (λ x → cong (fst J.C.post) (isContr→isProp four₁₆ x _) ∙ pres1 (snd J.C.post))
        using (independent)

      abstract
        triple : (v : Middle.Candidate) → Period 3 A (fst v)
        triple (v , t) = T.rec (S.squash₂ _ _) (λ { (w , p) → sym p ∙
          cong (fst J.C.post) (isContr→isProp four₁₆ w _) ∙ pres1 (snd J.C.post) }) (Shift.factor v t)

        negative : (v : Middle.Candidate) → pos 80 ℤ[ A ]· fst v ≡ U.inv (fst v)
        negative v = V.invUniqueR {g = fst v} {h = pos 80 ℤ[ A ]· fst v} (multiply A (fst v) 27 3 ∙ cong (pos 27 ℤ[ A ]·_) (triple v) ∙ rUnitℤ· A _)

    abstract
      identifies : (β : fst A) → First β → (f : F) → Middle.Member ∣ f ∣₂ → ∣ f ∣₂ ≡ β
      identifies β (v , t) f r = Read.independent (∣ f ∣₂ , r) v ∙ sym (V.invInv _)
        ∙ cong U.inv (sym (negative v)) ∙ sym (V.invUniqueR t)

    module Over (h : H) where
      private
        module Q = TodaTorsion.For (α 12) (degree 19 3) h using (module C; left-period)
        module W = GroupStr (snd Q.C.G)
        E = fst (Stem.step 8 9)

        abstract
          zero : (x : fst Q.C.R) → fst Q.C.post x ≡ 1π' _
          zero x = sym (W.·IdR _) ∙ cong (fst Q.C.post x W.·_) (sym (send {n = 2} Q.C.post x (two x)))
            ∙ Q.left-period (λ y → T.∣ invEq E y , secEq E y ∣₁) 3 (three 12) x
        module Single = Q.C.Read idGroupHom
          (λ x → cong (fst Q.C.pre) (isContr→isProp four₁₇ x _) ∙ pres1 (snd Q.C.pre)) zero
          using (independent)
        module Move = SameLeftClass (suspMap 18 b) (α 12) (degree 19 3) h using (member)

      abstract
        detects : Live h → (c : C) → Splice.C.Member h ∣ suspMap 26 c ∣₂ → ¬ (∣ c ∣₂ ≡ 1π' 27)
        detects (w , p) c t e = p (Single.independent w (_ , Move.member (step 11) _ t)
          ∙ cong (fst High.E) e ∙ pres1 (snd High.E))
