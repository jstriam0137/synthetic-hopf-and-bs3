{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernarySpliceLift where

-- Use the already marked seventh-stem system on S¹⁷. Its
-- desuspension β₁₆ gives both the right-hand bracket identity
-- for E⁵β₁₆ and the nonzero middle bracket with E⁴β₁₆.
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
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MarkedSeventh using (seventh-stem)
open import SuspensionComposition using (iterate; raise; module StableDegree)
open import BetaOne as B using (α₁)
open import SeventhSigns using (module Last)
open import TernarySplice using (Letters; H; K)
open import TernaryEndpoints using (module Change; module Axis; four-degree)
import TernarySpliceReading
import TernarySpliceObstruction
import ElevenEndpoints as Eleven
import StableTodaLift
import TodaFourSteps

letters : Letters
letters = record { α = α₁ ; three = B.three ; nonzero = B.nonzero ; step = B.step }
module A = Axis letters
private
  module R = TernarySpliceReading.At letters
  module D = TernarySpliceObstruction.At letters
Lifted = Σ[ h ∈ H ] Period 3 K ∣ h ∣₂ × D.Raised h × R.Live h

module By (s : Last.Signs) where
  private
    module V = Last.Signs s using (back; live; right; y; z)
    module G = GroupStr (snd Last.G)
    module Right = StableTodaLift.Raise (α₁ 12) (α₁ 15) (degree 22 3)
    module Move = Change (raise 19 16 4 (α₁ 12)) (α₁ 16)
      (raise 22 19 4 (α₁ 15)) (α₁ 19) (raise 22 22 4 (degree 22 3)) (degree 26 3) using (send)
    E = Stem.step 7 7
    H₀ = Stem.G 7 7
    stable = Stem.stabilize 11 4
    β = V.z

    abstract
      nonzero : ¬ (β ≡ 1π' 24)
      nonzero t = V.live (sym (G.·IdL _) ∙ cong (G._· V.y) (sym t) ∙ V.back)

      killed : Period 3 Last.G β
      killed = sym (multiply Last.G (fst V.right) 3 80)
        ∙ Chart.period 239 _ (seventh-stem 8) _

      above : D.Right.Member (fst (iterate 23 16 4) (fst V.right))
      above = Move.send (A.four-step 12) (A.four-step 15) (four-degree 22)
        _ (Right.even 2 _ (snd V.right))

    module On (g : Eleven.G) (p : fst (fst E) ∣ g ∣₂ ≡ β) where
      h = raise 22 15 4 g
      module L = TodaFourSteps.By 3 (α₁ 8) g using (module Start; send)

      abstract
        exact : Eleven.Z.Exact ∣ g ∣₂
        exact = (sym (retEq (fst E) _) ∙ cong (invEq (fst E))
          (homPresℤ· (GroupEquiv→GroupHom E) ∣ g ∣₂ (pos 3)
            ∙ cong (pos 3 ℤ[ Last.G ]·_) p ∙ killed ∙ sym (pres1 (snd E))) ∙ retEq (fst E) _) ,
          λ e → nonzero (sym p ∙ cong (fst (fst E)) e ∙ pres1 (snd E))

        lifted : D.Raised h
        lifted = (fst (iterate 23 16 4) (fst V.right) , above) , cong (fst (iterate 23 16 4)) p
          ∙ homPresℤ· (iterate 23 16 4) (fst V.right) (pos 80)

        initial : T.∥ L.Start.Candidate ∥₁
        initial = L.Start.from-null-classes (source-degree 15 3 (α₁ 8) ∙ B.three 8)
          (StableDegree.scale 7 7 3 g ∙ fst exact)

        live : L.Start.Candidate → R.Live h
        live (x , m) = (fst (fst stable) x , L.send (α₁ 12) h (A.four-step 8) refl x m) ,
          λ e → Eleven.live (α₁ 8) g (B.three 8 , B.nonzero 8) exact
            (subst L.Start.Member (sym (retEq (fst stable) x) ∙ cong (invEq (fst stable))
              (e ∙ sym (pres1 (snd stable))) ∙ retEq (fst stable) _) m)

        witness : T.∥ Lifted ∥₁
        witness = T.map (λ x → h , send {n = 3} (iterate 22 15 4) _ (fst exact) , lifted , live x) initial

  abstract
    exists : T.∥ Lifted ∥₁
    exists = choose (invEq (fst E) β) (secEq (fst E) β)
      where
      choose : (x : fst H₀) → fst (fst E) x ≡ β → T.∥ Lifted ∥₁
      choose = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) On.witness
