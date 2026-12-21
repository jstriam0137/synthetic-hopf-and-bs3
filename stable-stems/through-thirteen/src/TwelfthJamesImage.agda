{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthJamesImage where

-- Composites through S⁶ already realize the four elements of interest.
-- The suspended Hopf composites are the corresponding James values.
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
open import MuProduct using (module Right)
open import TwelfthBinary using (D; module Composites)
import TwelfthBinary
import SeventhDetection as Low
import ThirdJamesMark
import EtaTwoFibre
import JamesTest
import JamesOddLower
import BinaryExponent
import MuClassification as Mu
import NineJamesFour
import NineGeometricKernel
open IsGroupHom
open S using (∣_∣₂)

image : GroupHom Low.B (A 5)
image = compGroupHom bottom rise

abstract
  mono : isMono image
  mono {x} {y} p = Low.mono {x} {y} (cong (fst (iterate 14 4 2)) p)

  two : (x : fst Low.B) → Period 2 (A 5) (fst image x)
  two x = send {n = 2} image x (T.rec (S.squash₂ _ _) (λ t → NineJamesFour.Mark.exponent Low.B NineGeometricKernel.b
    (Mu.Charts.twelve-three t , Mu.Charts.mark t) x) Mu.simultaneous)

module At (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module J = TwelfthBinary.On h p
  module M = TwelfthBinary.Compare h p
  module F = EtaTwoFibre.On h p
  module R = Adj (S₊∙ 4) 13
  private
    module X = GroupStr (snd D)
    module V = GroupStr (snd (A 5))
    module Eta = Right (S₊∙ 3) 11

    module Over (a : S₊∙ 6 →∙ S₊∙ 3) (q : ∣ a ∣₂ ≡ d) where
      abstract
        formula : (g : S₊∙ 12 →∙ S₊∙ 3) →
          fst J.H (Composites.value a ∣ raise 11 2 3 g ∣₂ (1π' 14)) ≡ fst image ∣ g ∣₂
        formula g = cong (fst J.H) (cong (X._·_ ∣ a ∘∙ raise 11 2 3 g ∣₂)
          (pres1 (snd Eta.by-η)) ∙ X.·IdR _)
          ∙ L.Right.natural 13 4 (raise 11 2 2 g) h ∣ a ∣₂
          ∙ cong (S.map (_∘∙ raise 11 2 3 g)) (cong (fst (L.H h 4)) q
            ∙ ThirdJamesMark.On.mark h p d equation)
          ∙ sym (Post.natural 11 2 1 HopfMap 3 ∣ g ∣₂)

  Witness : fst Low.B → Type₀
  Witness x = T.∥ Σ[ a ∈ (S₊∙ 6 →∙ S₊∙ 3) ] Σ[ g ∈ (S₊∙ 12 →∙ S₊∙ 3) ]
    fst J.H (Composites.value a ∣ raise 11 2 3 g ∣₂ (1π' 14)) ≡ fst image x ∥₁

  abstract
    realizes : (x : fst Low.B) → Witness x
    realizes = S.elim (λ _ → isProp→isSet T.squash₁) λ g →
      S.elim {B = λ v → v ≡ d → Witness ∣ g ∣₂}
        (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
        (λ a q → T.∣ a , g , Over.formula a q g ∣₁) d refl

    exact : (x : fst D) → isInKer F.d (fst J.H x)
    exact x = F.F.Im-A→B⊂Ker-B→fib 12 _
      T.∣ fst (L.Source.down 13) x , sym (Iso.ret (fst R.adj) _) ∣₁

    annihilate : (x : fst Low.B) → isInKer F.d (fst image x)
    annihilate x = T.rec (S.squash₂ _ _) (λ { (a , g , q) →
      cong (fst F.d) (sym q) ∙ exact (Composites.value a ∣ raise 11 2 3 g ∣₂ (1π' 14)) }) (realizes x)

    realize : (x : fst D) → isInIm image (fst J.H x) → M.Realized x
    realize x = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (a , g , q) → a , ∣ raise 11 2 3 g ∣₂ , 1π' 14 , sym t ∙ sym q }) (realizes v) })

    period : (k : ℕ) (x : fst D) → Period (2 ^ k) D x → Period 8 (A 5) (fst J.H x)
    period k x r = remove k _ (BinaryExponent.times (A 5) 8 (2 ^ k) _ (send {n = 2 ^ k} J.H x r))
      (sym (multiply (A 5) (fst J.H x) 9 8) ∙ JamesOddLower.period _)
      where
      remove : (n : ℕ) (y : fst (A 5)) → Period (2 ^ n) (A 5) y → Period 9 (A 5) y → y ≡ V.1g
      remove zero y t z = sym (V.·IdR _) ∙ t
      remove (suc n) y t z = sym (V.·IdR y)
        ∙ cong (y V.·_) (sym (multiply (A 5) y 4 2 ∙ cong (pos 4 ℤ[ A 5 ]·_) w ∙ rUnitℤ· (A 5) (pos 4))) ∙ z
        where
        w : Period 2 (A 5) y
        w = remove n _ (BinaryExponent.commute (A 5) (2 ^ n) 2 y
          ∙ sym (multiply (A 5) y 2 (2 ^ n)) ∙ t) (BinaryExponent.times (A 5) 2 9 y z)
