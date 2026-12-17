{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaEvenTest where

-- A fourfold image with nonzero top at S⁷ detects the parity
-- of the class entering the exceptional boundary via σ₉.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; snotz; ·-comm)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesCyclicImage using (module Argument)
open import HopfLiftDesuspension using (suspend-composite-at)
open import UnstableClient using (fourteen-seven)
open import LowProducts using (η)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import QuaternionicImage using (B; G; E₃)
import OddFourthReduction
open OddFourthReduction.Coordinates using (top; module C; module V; module A; e; module U)
import StemSeven.EtaPre as P
import SevenAlgebra
import StemSeven.FourthStem
import SevenDescent as D
import EtaTop as T₇
import EtaFourfold
import BinaryRead
open IsGroupHom

Y = π'Gr 15 (S₊∙ 9)
read = compGroupHom top (Torsion.scale B (π'-comm 12 {A = S₊∙ 7}) 15)
right = P.With.At.by (η 10) (S₊∙ 4)
right₇ = P.With.At.by (η 10) (S₊∙ 7)
σ = V.generator

private
  module B₁ = GroupStr (snd T₇.B)
  module B₂ = GroupStr (snd (π'Gr 14 (S₊∙ 4)))
  module F = EtaFourfold.Test (π'-comm 12 {A = S₊∙ 7}) top fourteen-seven (seventh-stem 0)
  generator : (b : fst B) → Σ[ n ∈ ℤ ] n ℤ[ B ]· C.generator ≡ b
  generator b = pos (fst (invEq (fst fourteen-seven) b)) , C.generates b
  module Compare = BinaryRead.On C.generator generator right₇
  up = Torsion.scale B (π'-comm 12 {A = S₊∙ 7}) 60

  abstract
    tail : (v : π' 14 (S₊∙ 3)) → isInKer T₇.top (fst T₇.E₃ v)
    tail v = let e = fst (UnstableClient.quaternionic 13) in
      cong (fst T₇.top) (sym (cong (B₂._· fst T₇.E₃ v) (pres1 (snd T₇.post)) ∙ B₂.·IdL _))
      ∙ cong fst (retEq e (1π' 15 , v))

    through : (v : fst G) → fst T₇.top (fst right v) ≡ fst right₇ (fst top v)
    through v = let b = fst (invEq e v)
                    a = snd (invEq e v)
                    r = compGroupHom right T₇.top in
      cong (fst r) (sym (secEq e v)) ∙ pres· (snd r) (fst A.post b) (fst E₃ a)
      ∙ cong₂ B₁._·_ (cong (fst T₇.top) (sym (P.With.commute (η 10) (StemSeven.FourthStem.q) b))
          ∙ high _) (low a) ∙ B₁.·IdR _
      where
      high : (u : fst T₇.B) → fst T₇.top (fst T₇.post u) ≡ u
      high u = cong (fst T₇.top) (sym (cong (fst T₇.post u B₂.·_) (pres1 (snd T₇.E₃)) ∙ B₂.·IdR _))
        ∙ cong fst (retEq (fst (UnstableClient.quaternionic 13)) (u , 1π' 14))
      low : (a : π' 13 (S₊∙ 3)) → isInKer T₇.top (fst right (fst E₃ a))
      low = S.elim (λ _ → S.isSetPathImplicit) λ g →
        cong (fst T₇.top) (cong S.∣_∣₂ (sym (suspend-composite-at 12 13 g (η 10))))
          ∙ tail S.∣ g ∘∙ η 10 ∣₂

    even : (v : fst G) → isInKer T₇.top (fst right v) → pos 4 ℤ[ B ]· fst read v ≡ U.1g
    even v p = sym (multiply B (fst top v) 4 15)
      ∙ Compare.transfer D.extra-nonzero (SevenAlgebra.source _) up (F.twice C.generator)
        (fst top v) (sym (through v) ∙ p)

module Detect {K : Group₀} (comm : StemSeven.TorsionTransfer.Comm K) (i : GroupHom G K) (d : GroupHom Y K)
  (test : (v : fst G) → isInKer i v → isInKer read v)
  (a : fst G) (lifted : fst i a ≡ pos 15 ℤ[ K ]· fst d σ)
  (p : isInKer T₇.top (fst right a)) where
  module Scale = EtaFourfold.Test (π'-comm 12 {A = S₊∙ 7}) top fourteen-seven (seventh-stem 0)
  open Scale.Detect comm i d test a lifted (even a p) public using (impossible)
