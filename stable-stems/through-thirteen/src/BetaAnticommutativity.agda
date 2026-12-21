{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BetaAnticommutativity where

-- The two indeterminacy maps for the triple alpha bracket on S⁶
-- are negatives after three suspensions. Detect their signs on the
-- companion bracket ⟨α₆,α₉,3ι₁₂⟩ rather than commuting smash factors.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (thirteen-six)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import HigherStems.HopfPrimary using (module Three)
open import SuspensionComposition using (iterate)
open import BetaOne as B using (α₁)
open import BetaTriple using (post; post-three)
open import TenthComplete using (module Lower)
open import ThirdStageRaise using (step)
import ThirdStageRaise
import ThirdSigned
import BetaTriple
import TodaCoset
import TodaSuspension
import NineSpectrumShuffle
import TernaryComparison

module K = BetaTriple.Shift.K
open K.C public using (G; L; R; pre)
E³ = iterate 12 5 3

private
  open IsGroupHom
  f = α₁ 1
  g = α₁ 4
  h = α₁ 7
  d = degree 11 3
  module A = GroupStr (snd L)
  module X = GroupStr (snd G)
  module Y = GroupStr (snd R)
  module C = Chart 59 L thirteen-six
  module U = TodaCoset.For f g d
  module V = TodaCoset.For g d h
  module J = NineSpectrumShuffle.At f g d h
  module S = TodaSuspension.Between f g d

  opposite : GroupHom L G
  opposite = (λ x → fst post (Y.inv (fst E³ x))) , makeIsGroupHom λ x y →
    cong (fst post) (cong Y.inv (pres· (snd E³) x y) ∙ GroupTheory.invDistr R _ _
      ∙ π'-comm 14 {A = S₊∙ 9} _ _) ∙ pres· (snd post) _ _

  abstract
    gen : (x : fst L) → Σ[ n ∈ ℕ ] pos n ℤ[ L ]· C.generator ≡ x
    gen x = fst (invEq (fst thirteen-six) x) , C.generates x

    before : T.∥ J.L.Left ∥₁
    before = T.rec T.squash₁ (λ { (t , p) → T.map (λ x → fst (fst x))
      (TodaSuspension.Between.member-at (α₁ 0) (α₁ 3) (α₁ 6) f g h (step 0) (step 3) (step 6) t p) }) Lower.exists

    middle : T.∥ J.R.Left ∥₁
    middle = Iso.fun ST.PathIdTrunc₀Iso (source-degree 11 3 g ∙ B.three 4)

    after : T.∥ J.R.Right ∥₁
    after = Iso.fun ST.PathIdTrunc₀Iso
      (cong (fst (π'∘∙Hom 14 d)) (sym (B.step 6)) ∙ target-degree (α₁ 6) 3
        ∙ cong (pos 3 ℤ[ Three.G 7 ]·_) (B.step 6) ∙ B.three 7)

    raised : (x : fst L) → U.B.K.Member x → ThirdSigned.R.Member (Y.inv (fst E³ x))
    raised x p = subst ThirdSigned.R.Member (presinv (snd (iterate 13 6 2)) _)
      (ThirdStageRaise.right _ (S.member-at (α₁ 2) (α₁ 5) (degree 12 3)
        (step 1) (step 4) (ordinary-degree-class 11 3) x p))

    nonzero : (r : ThirdSigned.R.Candidate) → ¬ (fst post (fst r) ≡ X.1g)
    nonzero r z = T.rec Empty.isProp⊥ (λ { (x , p) → Lower.order-nine x p
      (transport (sym (BetaTriple.criterion x p r)) z) }) Lower.exists

    signs : (r : ThirdSigned.R.Candidate) (m : ThirdSigned.M.Candidate) →
      X.inv (fst post (fst m)) ≡ fst post (fst r)
    signs r m = sym (X.·IdL _) ∙ cong (X._· X.inv (fst post (fst m))) (sym zero)
      ∙ sym (X.·Assoc _ _ _) ∙ cong (fst post (fst r) X.·_) (X.·InvR _) ∙ X.·IdR _
      where
      y : fst R
      y = fst r Y.· fst m
      zero : fst post (fst r) X.· fst post (fst m) ≡ X.1g
      zero = sym (pres· (snd post) (fst r) (fst m))
        ∙ sym (snd (inverse 3 80 2 53 refl) G _ (post-three y))
        ∙ cong (pos 2 ℤ[ G ]·_) (sym (homPresℤ· post y (pos 80))
          ∙ cong (fst post) (ThirdSigned.post r m) ∙ pres1 (snd post))
        ∙ rUnitℤ· G (pos 2)

  module Test = TernaryComparison.At C.generator gen pre opposite
    (K.right-period 3 (B.three 7) C.generator) (post-three (Y.inv (fst E³ C.generator)))

  abstract
    test : J.L.Left → J.R.Left → J.R.Right → (x : fst L) → fst pre x ≡ fst opposite x
    test p q s = Test.compare (J.L.value p q)
      (J.With.shuffle p q s (isConnectedSubtr 3 4 (sphereConnected 6)) ∙ signs r m)
      (nonzero r)
      where
      r : ThirdSigned.R.Candidate
      r = _ , raised (J.L.value p q) (transport (U.B.agree (J.L.value p q)) T.∣ p , q , refl ∣₁)
      m : ThirdSigned.M.Candidate
      m = _ , transport (V.B.agree (J.R.value q s)) T.∣ q , s , refl ∣₁

abstract
  interchange : (x : fst L) → fst pre x ≡ X.inv (fst post (fst E³ x))
  interchange x = T.rec3 (X.is-set _ _) (λ p q s → test p q s x
    ∙ presinv (snd post) (fst E³ x)) before middle after
