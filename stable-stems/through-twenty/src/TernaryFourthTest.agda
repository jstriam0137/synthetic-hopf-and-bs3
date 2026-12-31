{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryFourthTest where

-- Read ⟨α₁,3,c⟩ at any nonzero order-three class c in stem 11.
-- Changing c only multiplies its value. The possible translation
-- terms are zero by stems 4 and 12.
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
open import TernarySplice using (Letters; L; C; Z)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
import TodaCoset

Exact : C → Type₀
Exact c = Period 3 L ∣ c ∣₂ × (¬ (∣ c ∣₂ ≡ 1π' 27))

Spans = (c w : C) → Exact c → Period 3 L ∣ w ∣₂ → Σ[ n ∈ ℕ ] pos n ℤ[ L ]· ∣ c ∣₂ ≡ ∣ w ∣₂

module At (u : Letters) {D : Group₀} (read : GroupHom Z D) where
  open Letters u
  module A (w : C) = Toda.Bracket a (degree 15 3) w
  Seed = Σ[ w ∈ C ] Period 3 L ∣ w ∣₂ × (Σ[ z ∈ fst Z ] A.Member w z × (¬ isInKer read z))

  module Given (four : isContr (fst (π'Gr 16 (S₊∙ 13))))
    (twelve : isContr (fst (π'Gr 27 (S₊∙ 16)))) (orbit : Spans) where
    module On (w : C) where
      private
        module Q = TodaCoset.For a (degree 15 3) w using (module Read; post; pre)
        module V = GroupStr (snd D)
        module R = Q.Read read
          (λ x → cong (fst read) (cong (fst Q.pre) (isContr→isProp four x _)
            ∙ pres1 (snd Q.pre)) ∙ pres1 (snd read))
          (λ y → cong (fst read) (cong (fst Q.post) (isContr→isProp twelve y _)
            ∙ pres1 (snd Q.post)) ∙ pres1 (snd read)) using (independent)

      module From (c : C) (n : ℕ) (p : pos n ℤ[ L ]· ∣ c ∣₂ ≡ ∣ w ∣₂) where
        private
          module Pre = Natural.Pre a (degree 15 3) c (degree 26 n) using (class-map; member)
          module Move = Natural.SameRightClass a (degree 15 3) (c ∘∙ degree 26 n) w using (member)

          abstract
            times : (z : fst Z) → Pre.class-map z ≡ pos n ℤ[ Z ]· z
            times = S.elim (λ _ → S.isSetPathImplicit) (ordinary-source-degree 26 n)

        abstract
          detects : (x : fst Z) → A.Member w x → ¬ isInKer read x →
            (z : fst Z) → A.Member c z → ¬ isInKer read z
          detects x m live z r t = live (R.independent (x , m) (Pre.class-map z ,
            Move.member (source-degree 26 n c ∙ p) _ (Pre.member z r))
            ∙ cong (fst read) (times z) ∙ homPresℤ· read z (pos n)
            ∙ cong (pos n ℤ[ D ]·_) t ∙ rUnitℤ· D (pos n))

    abstract
      detects : Seed → (c : C) → Exact c → (z : fst Z) → A.Member c z → ¬ isInKer read z
      detects (w , t , x , m , nz) c exact =
        let n , p = orbit c w exact t in On.From.detects w c n p x m nz
