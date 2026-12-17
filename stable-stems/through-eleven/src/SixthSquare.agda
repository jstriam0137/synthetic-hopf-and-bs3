{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthSquare where

private
  module SixthExclusion where
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
    open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.Data.Empty as Empty
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.SetTruncation as S
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import SuspensionComposition using (iterate; module Post)
    open IsGroupHom
    open S using (∣_∣₂)

    -- Reading the quaternionic top coordinate, suspending twice and
    -- composing with ν₆ descends across both E₄ and E₅.
    open import EtaKernelTests using (A; E)
    open import EtaTop using (post; E₃; read; target; on-susp; kills)
    open import StemSeven.FourthStem using (q)
    open import SevenDescent using (upper)
    open import StableStems.SeventhRange using () renaming (projection to σ)
    open import LowProducts using (ν; η; ν·η)
    open import UnstableClient using (quaternionic)
    import EleventhDescent as D
    import StemSeven.EtaPre as Pre
    import NineWhitehead as N
    import FifthImage
    import SixthShuffle

    private
      abstract
        descend : {G H K : Group₀} (f : GroupHom G H) (g : GroupHom G K) →
          ((x : fst G) → isInKer f x → isInKer g x) → (x y : fst G) →
          fst f x ≡ fst f y → fst g x ≡ fst g y
        descend {G} {H} {K} f g h x y p = GroupTheory.·CancelR K (C.inv (fst g y))
          (cong (fst g x C.·_) (sym (presinv (snd g) y)) ∙ sym (pres· (snd g) x (A.inv y))
            ∙ h _ (pres· (snd f) x (A.inv y) ∙ cong₂ B._·_ p (presinv (snd f) y) ∙ B.·InvR _)
            ∙ sym (C.·InvR _))
          where
          module A = GroupStr (snd G)
          module B = GroupStr (snd H)
          module C = GroupStr (snd K)

    f = iterate 14 3 2
    P = SixthShuffle.post
    detector = compGroupHom read P
    axis = compGroupHom upper P

    private
      module A = GroupStr (snd A)
      module B = GroupStr (snd D.B)

      abstract
        first : (b : fst EtaTop.B) → fst read (fst post b) ≡ fst upper b
        first b = cong (fst read) (sym (cong (fst post b A.·_) (pres1 (snd E₃)) ∙ A.·IdR _))
          ∙ cong (fst upper) (cong fst (retEq (fst (quaternionic 13)) (b , 1π' 14)))

      pre = LowProducts.StableRight.precompose 7 1 (σ 1) (S₊∙ 6)
      abstract
        product : fst P N.ησ ≡ 1π' 17
        product = cong ∣_∣₂ (sym (∘∙-assoc (ν 1) (η 6) (σ 1)))
          ∙ cong (fst pre) (ν·η 0) ∙ pres1 (snd pre)

        exceptional : isInKer detector (fst post N.bottom)
        exceptional = cong (fst P) (first N.bottom ∙ N.desuspend) ∙ product

        zero : (x : fst A) → isInKer f x → isInKer detector x
        zero x p = T.rec (B.is-set _ _) (Sum.rec
          (λ a → cong (fst P) (kills x a) ∙ pres1 (snd P))
          (λ a → cong (fst P) (descend E read kills x (fst post N.bottom) a) ∙ exceptional)) (FifthImage.kernel (fst E x) p)

    abstract
      separate : (x : π' 14 (S₊∙ 3)) (b : fst EtaTop.B) →
        fst (iterate 13 2 3) x ≡ fst axis b → isInKer (iterate 13 2 3) x
      separate x b p = p ∙ cong (fst P) (sym (first b))
        ∙ descend f detector zero (fst post b) (fst E₃ x)
          (Post.natural 14 6 3 q 2 b ∙ sym p)
        ∙ cong (fst P) (on-susp x) ∙ pres1 (snd P)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspensionComposition using (iterate; module Post)
open IsGroupHom
open S using (∣_∣₂)

-- The entire kernel of E₆ misses nonzero triple suspensions
-- from S³. No identification of the right-hand Toda bracket
-- and no nonvanishing hypothesis on w₆ν₁₁² are required.
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StableStems.Range using (module Stem)
open import MarkedSixth using (sixth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import LowProducts using (ν; ν²; ν·ν)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SixthImage using (module W; attaching)
open import SixthCriterion using (wν²)
open import PrimaryStable using (up; generator)
open import EleventhDescent using (B)
open import SixHopfNu using (right)
import SixAxes
import NuBar
import Epsilon
import NineProducts
import EighthClassification as Eight
import StemSeven.EtaPre as Pre
import SixthResidues as R
import SixthShuffle
private module D = SixthExclusion
import EtaTop

private
  V = π'Gr 13 (S₊∙ 6)
  x : fst V
  x = ∣ W.w ∘∙ ν 6 ∣₂
  module A = GroupStr (snd B)
  module C = GroupStr (snd (ℤGroup/ 2))
  e = SixAxes.fourteen-six
  low = fst (fst e) R.ε

  abstract
    twice : (v : fst (Stem.G 8 0)) → pos 2 ℤ[ Stem.G 8 0 ]· v ≡ 1π' 18
    twice v = let i , j = invEq (fst Eight.stable) v in
      cong (pos 2 ℤ[ Stem.G 8 0 ]·_) (sym (secEq (fst Eight.stable) v))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom Eight.stable) (i , j) (pos 2))
      ∙ cong (fst (fst Eight.stable)) (λ t → Chart.period 1 (ℤGroup/ 2)
          Cubical.Algebra.Group.MorphismProperties.idGroupEquiv i t ,
          Chart.period 1 (ℤGroup/ 2) Cubical.Algebra.Group.MorphismProperties.idGroupEquiv j t)
      ∙ pres1 (snd Eight.stable)

    axis : fst up low ≡ Epsilon.ε
    axis = cong (fst up) SixAxes.second ∙ generator

    nz : ¬ isInKer up low
    nz p = Epsilon.nonzero (sym axis ∙ p)

    dies : isInKer up x
    dies = cong (fst (iterate 14 6 3))
      (cong ∣_∣₂ (suspend-composite-at 10 13 W.w (ν 6))
        ∙ cong (fst (Pre.With.At.by (ν 6) (S₊∙ 7))) W.square-suspends-to-zero
        ∙ pres1 (snd (Pre.With.At.by (ν 6) (S₊∙ 7))))
      ∙ pres1 (snd (iterate 14 6 3))

    value : fst right x ≡ wν²
    value = cong ∣_∣₂ (∘∙-assoc W.w (ν 6) (ν 9)) ∙ cong (fst attaching) (ν·ν 3)

    triple : pos 3 ℤ[ B ]· fst right x ≡ wν²
    triple = cong (pos 3 ℤ[ B ]·_) value
      ∙ cong (wν² A.·_) (sym (homPresℤ· attaching ∣ Stem.suspend 6 ν² 3 ∣₂ (pos 2))
        ∙ cong (fst attaching) (Chart.period 1 _ (sixth-stem 3) _) ∙ pres1 (snd attaching))
      ∙ A.·IdR _

  module At (u : fst V) (b : fst EtaTop.B) (p : fst up u ≡ NuBar.ν̄)
            (q : pos 2 ℤ[ B ]· fst right u ≡ fst D.axis b) where
    module L = R.Cover.At e up twice nz u (λ h → NuBar.nonzero (sym p ∙ h))
      (λ h → NineProducts.different (sym axis ∙ sym h ∙ p))
    module F = L.Map right D.axis b q
    abstract
      hit : isInIm D.axis wν²
      hit = let v , t = F.factor x dies in T.∣ v , sym t ∙ triple ∣₁

abstract
  factor : isInIm D.axis wν²
  factor = T.rec T.squash₁ (λ { (u , b , p , q) → At.hit u b p q }) SixthShuffle.exists

  separate : (a : π' 14 (S₊∙ 3)) → fst (iterate 13 2 3) a ≡ wν² → isInKer (iterate 13 2 3) a
  separate a p = T.rec (S.squash₂ _ _) (λ { (b , t) → D.separate a b (p ∙ sym t) }) factor

-- Any lift of a stable direction different from 0 and ε has
-- odd first coordinate in C₂₄ × C₂. If applying ν₁₄ to it
-- yielded an involution, the same residue calculation would
-- force [ι₆,ι₆]ν₁₁² to vanish.
module Direction (v : fst V) (live : ¬ isInKer up v)
    (different : ¬ (fst up v ≡ Epsilon.ε)) where
  private
    module L = R.Cover.At e up twice nz v live (λ h → different (h ∙ axis))
    constant : GroupHom B B
    constant = (λ _ → A.1g) ,
      Cubical.Algebra.Group.MorphismProperties.makeIsGroupHom (λ _ _ → sym (A.·IdR _))

  abstract
    detects : pos 2 ℤ[ B ]· fst right v ≡ A.1g → wν² ≡ A.1g
    detects q = sym triple ∙ snd (L.Map.factor right constant A.1g q x dies)
