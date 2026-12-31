{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeSwitch where

-- The switch in the fourth observation leaves both the projection
-- to the third stage and the chosen Sq⁴ nullhomotopy unchanged.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (coordinates; R)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr; isConnectedPath)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
import TwentyFoldRead
import ReflectedCoextension
open ST using (∣_∣₂)
open IsGroupHom using (pres1)

import HopfInvariantOne.Geometry.FiberCofiberEvaluation as Cell
open import TwentyRelativeColumn using (module E; module U)
import TwentyRelativeColumn
import SimultaneousTransgression as Trans

module On (l : Bool) (X : Pointed₀) (o : Observations X (coordinates P3)) (c : isConnected 44 (typ X)) where
  open TwentyFoldRead.On l X o using (module C; read)
  q = C.F.q
  Y = C.next
  p = C.projection
  F = fiber∙ (Sq⁺∙ 60 4)
  Z : Pointed₀
  Z = (typ C.B × typ F) , (pt C.B , pt F)

  j : Y →∙ Z
  j = (λ z → fst p z , fst read z) , λ i → snd p i , snd read i

  abstract
    connected : isConnected 40 (typ Z)
    connected = connected-sigma 40 (isConnectedSubtr 40 4 (C.connected c))
      (λ _ → connected-sigma 40 (isConnectedSubtr 40 21 (isConnectedEM {G' = ℤ/2} 60))
        (λ a → isConnectedPath 40 (isConnectedSubtr 41 24 (isConnectedEM {G' = ℤ/2} 64))
          (fst (Sq⁺∙ 60 4) a) _))

  private module L = Cell.Evaluation q using (evaluation)

  Incident : (n : ℕ) → coHomRed n ℤ/2 Y → coHomRed (suc n) ℤ/2 E.L → Type₀
  Incident n b db = coHomFun∙ (suc n) L.evaluation db ≡ fst (LES.Sequence.connecting p ℤ/2 n) b

  module At (b₃ : coHomRed 60 ℤ/2 Y) (b₄ : coHomRed 61 ℤ/2 Y) (b₅ : coHomRed 63 ℤ/2 Y)
    (i₃ : Incident 60 b₃ (E.expression 18 (R 3)))
    (i₄ : Incident 61 b₄ (E.expression 19 (R 4)))
    (i₅ : Incident 63 b₅ (E.expression 21 (R 5)))
    (D : Pointed₀) (small : (i : ℕ) → 2 + i < 60 → (a : coHomRed (2 + i) ℤ/2 D) → a ≡ 0ₕ∙ _)
    (x : coHomRed 60 ℤ/2 D) where
    module A = TwentyRelativeColumn.On D small x
    Result = Σ[ w ∈ (D →∙ Y) ] (j ∘∙ w ≡ const∙ _ _) × (coHomFun∙ 60 w b₃ ≡ 0ₕ∙ 60)
      × (coHomFun∙ 61 w b₄ ≡ SqRed⁺ 60 1 x) × (coHomFun∙ 63 w b₅ ≡ 0ₕ∙ 63)

    module With (a : A.S →∙ E.factors (6 , tt)) (e : ∣ a ∣₂ ≡ fst (U.up 60 {A = D}) x) where
      private module V = A.With a e using (five; four; three; v)
      module B (n : ℕ) = Trans.Along.At q D n V.v
      w = B.w 60

      abstract
        three : coHomFun∙ 60 w b₃ ≡ 0ₕ∙ 60
        three = U.up-injective 60 {A = D} (sym (B.pull 60 b₃ _ i₃)
          ∙ V.three ∙ sym (pres1 (snd (U.up 60 {A = D}))))

        four : coHomFun∙ 61 w b₄ ≡ SqRed⁺ 60 1 x
        four = U.up-injective 61 {A = D} (sym (B.pull 61 b₄ _ i₄) ∙ V.four)

        five : coHomFun∙ 63 w b₅ ≡ 0ₕ∙ 63
        five = U.up-injective 63 {A = D} (sym (B.pull 63 b₅ _ i₅)
          ∙ V.five ∙ sym (pres1 (snd (U.up 63 {A = D}))))

        null : ∣ j ∘∙ w ∣₂ ≡ ∣ const∙ _ _ ∣₂
        null = ReflectedCoextension.point (isConnectedSubtr 3 37 connected)
          (j ∘∙ w) (const∙ _ _) (λ i _ → snd (j ∘∙ w) i)

      result : T.∥ Result ∥₁
      result = T.map (λ h → w , h , three , four , five) (Iso.fun ST.PathIdTrunc₀Iso null)

    abstract
      exists : T.∥ Result ∥₁
      exists = T.rec T.squash₁ (λ { (a , e) → With.result a e }) (ST.elim
          {B = λ z → T.∥ Σ[ a ∈ (A.S →∙ E.factors (6 , tt)) ] ∣ a ∣₂ ≡ z ∥₁}
          (λ _ → isProp→isSet T.squash₁) (λ a → T.∣ a , refl ∣₁) (fst (U.up 60 {A = D}) x))
