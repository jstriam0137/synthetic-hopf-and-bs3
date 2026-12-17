{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixHopfNu where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (ℤ; pos)
import Cubical.Data.Empty
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fifth-stem)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import HopfLiftDesuspension using (suspend-composite-at)
open import LowProducts using (module StableRight; unit-left; ν; ν·ν)
open import SixHopfParity using (module L; I₁₁; id₁₁)
open import SixDescent using (A₆; E₅; E₆; module Parity)
open import SuspensionComposition using (iterate)
import SixHopfParity
import SixJames
import BinaryRead
import StemSeven.EtaPre as Pre
open IsGroupHom
open ST using (∣_∣₂)

-- The ν-square detects precisely the parity needed for descent.
V = Stem.G 3 6
W = Stem.G 6 3
pre = StableRight.precompose 3 9 (ν 9) (S₊∙ 11)
right = StableRight.precompose 3 9 (ν 9) (S₊∙ 6)
private
  module Cy = Chart 23 V (third-stem 6)
  span : (x : fst V) → Σ[ n ∈ ℤ ] n ℤ[ V ]· Cy.generator ≡ x
  span x = pos (fst (invEq (fst (third-stem 6)) x)) , Cy.generates x
  module Test = BinaryRead.On Cy.generator span pre
  scale = Torsion.scale V (π'-comm 12 {A = S₊∙ 11}) 12

  abstract
    nz : ¬ isInKer pre Cy.generator
    nz p = fzero≠fone {k = 0} (sym (retEq (fst (sixth-stem 3)) (0 , tt)) ∙ cong (invEq (fst (sixth-stem 3)))
      (pres1 (snd (sixth-stem 3)) ∙ sym p ∙ cong (fst pre) (third-stem-at-one 6)
        ∙ ν·ν 3 ∙ sym (sixth-stem-at-one 3)) ∙ retEq (fst (sixth-stem 3)) (1 , tt))

module At (h : SixJames.James) (p : SixJames.Agreement h) where
  open SixHopfParity.At h p using (module Mid; twice)
  module Q = Parity E₅ (L.H h 12) (π'-comm 12 {A = S₊∙ 11}) (third-stem 6) Mid.exact E₆

  private
    abstract
      correct : Q.Correct
      correct z = T.rec T.squash₁ (λ { (d , hd) → subst (λ u → T.∥ Σ[ w ∈ fst A₆ ]
            Σ[ e ∈ fst (L.H h 12) w ≡ pos 2 ℤ[ V ]· u ] isInKer E₆ w ∥₁)
          (secEq (fst (Stem.step 3 5)) z) (on-source d hd (invEq (fst (Stem.step 3 5)) z)) }) twice
        where
        on-source : (d : π' 11 (S₊∙ 6)) → fst (L.H h 9) d ≡ pos 2 ℤ[ I₁₁ ]· id₁₁ →
          (a : fst (Stem.G 3 5)) → T.∥ Σ[ w ∈ fst A₆ ]
            Σ[ r ∈ fst (L.H h 12) w ≡ pos 2 ℤ[ V ]· fst (fst (Stem.step 3 5)) a ] isInKer E₆ w ∥₁
        on-source d hd = ST.elim (λ _ → isProp→isSet T.squash₁) λ β →
          let g = Pre.With.At.by β (S₊∙ 11) in
          T.∣ ST.map (_∘∙ suspMap 12 β) d , (L.Right.natural 12 9 β h d
            ∙ cong (fst g) hd ∙ homPresℤ· g id₁₁ (pos 2)
            ∙ cong (pos 2 ℤ[ V ]·_) (unit-left (suspMap 12 β))) , vanish β d ∣₁
          where
          vanish : (β : S₊∙ 13 →∙ S₊∙ 10) (d : π' 11 (S₊∙ 6)) →
            isInKer E₆ (ST.map (_∘∙ suspMap 12 β) d)
          vanish β = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
            cong ∣_∣₂ (suspend-composite-at 10 13 u (suspMap 12 β))
            ∙ cong (fst (Pre.With.At.by (suspMap 12 β) (S₊∙ 7))) (isContr→isProp (fifth-stem 0) ∣ suspMap 10 u ∣₂ (1π' 12)) ∙ pres1 (snd (Pre.With.At.by (suspMap 12 β) (S₊∙ 7)))

  abstract
    descend : (v : fst A₆) → isInKer (L.H h 15) (fst right v) →
      isInIm (iterate 12 4 2) (fst E₆ v)
    descend v kill = Q.descend correct v (Test.transfer nz (Chart.period 1 W (sixth-stem 3) _)
      scale (sym (multiply V Cy.generator 2 12) ∙ Cy.period _) _
      (sym (L.Right.natural 15 12 (ν 8) h v) ∙ kill))
