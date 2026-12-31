{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarStageValue where

-- The marked comparison 2σ² = W₁₅ fills the left face in J₂(S¹⁵).
-- Sliding the double to the outer σ makes the other ambiguity
-- invisible after multiplication by 63.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms

private module NuStarStageAction where
  -- Evaluate the right-hand indeterminacy after projection to S¹⁶.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Homotopy.Group.Base using (1π'; π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import LowProducts using (ν; module StableRight)
  open import DoubledCone using (module LevelAt)
  open import ChosenSquareTrack using (v; filled; chosen; marked)
  open import NuStarStageParity using (j; module J; module M; read; w)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import SuspensionComposition using (iterate; module Post)
  import MarkedNullHopf
  import NuStarStageParity as Parity
  import SuspensionDoubling
  import TodaFixedImage
  open ST using (∣_∣₂)
  open IsGroupHom

  f = σ 6 ∘∙ LevelAt.two 20
  g = σ 13
  h = ν 24
  private
    module A = GroupStr (snd J.Y)
    module B = GroupStr (snd (π'Gr 32 (S₊∙ 22)))
    e = ∣ idfun∙ (S₊∙ 22) ∣₂
  abstract
    double : (u : S₊∙ 33 →∙ S₊∙ 22) →
      ∣ LevelAt.two 20 ∘∙ u ∣₂ ≡ (∣ u ∣₂ B.· ∣ u ∣₂)
    double u = pres· (snd (StableRight.precompose 11 9 u (S₊∙ 22))) e e
      ∙ cong₂ B._·_ (cong ∣_∣₂ (∘∙-idʳ u)) (cong ∣_∣₂ (∘∙-idʳ u))

    effect : (u : S₊∙ 33 →∙ S₊∙ 22) → fst read ∣ (j ∘∙ f) ∘∙ u ∣₂ ≡
      (∣ σ 7 ∘∙ suspMap 32 u ∣₂ A.· ∣ σ 7 ∘∙ suspMap 32 u ∣₂)
    effect u = cong (fst read) (cong ∣_∣₂ (∘∙-assoc j f u))
      ∙ M.InDegree.realize-bottom 32 ∣ f ∘∙ u ∣₂
      ∙ cong (fst E) (cong ∣_∣₂ (∘∙-assoc (σ 6) (LevelAt.two 20) u)
        ∙ cong (fst post) (double u) ∙ pres· (snd post) ∣ u ∣₂ ∣ u ∣₂)
      ∙ pres· (snd E) ∣ σ 6 ∘∙ u ∣₂ ∣ σ 6 ∘∙ u ∣₂
      ∙ cong₂ A._·_ d d
      where
      E : GroupHom (π'Gr 32 (S₊∙ 15)) J.Y
      E = suspMapπ'Hom {A = S₊∙ 15} 32
      post : GroupHom (π'Gr 32 (S₊∙ 22)) (π'Gr 32 (S₊∙ 15))
      post = π'∘∙Hom 32 (σ 6)
      d : ∣ suspMap 32 (σ 6 ∘∙ u) ∣₂ ≡ ∣ σ 7 ∘∙ suspMap 32 u ∣₂
      d = cong ∣_∣₂ (suspend-composite-at 21 32 (σ 6) u)

private module StageBracketSelection where
  -- A specified track in the second James stage determines the image
  -- of the bracket whenever the other track has zero image variation.
  open import Cubical.Foundations.HLevels using (isSetΣ)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  import TodaFixedImage
  open ST using (∣_∣₂)

  module At {m : ℕ} {Y Z X U : Pointed₀} (j : Z →∙ X) (f : Y →∙ Z)
      (g : U →∙ Y) (h : S₊∙ (suc m) →∙ U)
      (v : U →∙ Z) (filled : j ∘∙ v ≡ const∙ _ _) where
    module A = TodaFixedImage.At (j ∘∙ f) g h
    open A.A.K using (LeftNull; RightNull; Member; Classes; value)

    private
      abstract
        left : f ∘∙ g ≡ v → LeftNull
        left p = ∘∙-assoc j f g ∙ cong (j ∘∙_) p ∙ filled

    abstract
      mark : {w : U →∙ Z} → ∣ v ∣₂ ≡ ∣ w ∣₂ → ST.∥ f ∘∙ g ≡ v ∥₂ → ∣ f ∘∙ g ∣₂ ≡ ∣ w ∣₂
      mark {w} path = ST.rec {B = ∣ f ∘∙ g ∣₂ ≡ ∣ w ∣₂} ST.isSetPathImplicit (λ p → cong ∣_∣₂ p ∙ path)

    module Given {G : Group₀} (test : GroupHom (π'Gr (suc m) X) G)
        (kills : (u : S₊∙ (suc (suc m)) →∙ Y) → isInKer test ∣ (j ∘∙ f) ∘∙ u ∣₂)
        (right : T.∥ RightNull ∥₁) where
      private module Choice (p : f ∘∙ g ≡ v) = A.For test kills (left p) right
      Witness : fst G → Type
      Witness z = T.∥ Σ[ x ∈ Classes ] Member x × (fst test x ≡ z) ∥₁
      abstract
        selected : ST.∥ f ∘∙ g ≡ v ∥₂ → Σ[ z ∈ fst G ] Witness z
        selected = ST.rec {B = Σ[ z ∈ fst G ] Witness z}
          (isSetΣ (GroupStr.is-set (snd G)) (λ _ → isProp→isSet T.squash₁))
          (λ p → Choice.image p , T.map (λ q → value (left p , q) ,
            T.∣ (left p , q) , refl ∣₁ , sym (Choice.computes p q)) right)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr; π'∘∙Hom; ∙Π)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (ν; module StableRight)
open import DoubledCone using (module LevelAt)
open import ChosenSquareTrack using (v; filled; chosen; marked)
open import NuStarStageParity using (j; module J; module M; read; w)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspensionComposition using (iterate; module Post)
import MarkedNullHopf
import NuStarStageParity as Parity
import StageBracketStarts

open ST using (∣_∣₂)
open IsGroupHom

open NuStarStageAction public using (f; g; h; effect)
private
  module A = GroupStr (snd J.Y)
  module B = GroupStr (snd (π'Gr 32 (S₊∙ 22)))
  module Select = StageBracketSelection.At {m = 31} {Y = S₊∙ 22} {Z = S₊∙ 15}
    {X = M.stage} {U = S₊∙ 29} j f g h v filled
  module Move = StageBracketStarts.At {d = 20} {n = 27} {Y = S₊∙ 15} (σ 6) (σ 12)
  abstract
    against : ST.∥ f ∘∙ g ≡ v ∥₂
    against = Move.against v chosen

    product : ∣ f ∘∙ g ∣₂ ≡ ∣ w ∣₂
    product = Select.mark {w = w} marked against

    null : ∣ g ∘∙ h ∣₂ ≡ 1π' 32
    null = sym (Post.natural 21 18 11 (σ 3) 10 ∣ ν 14 ∣₂)
       ∙ cong (fst (iterate 21 11 10)) MarkedNullHopf.full ∙ pres1 (snd (iterate 21 11 10))

    right : T.∥ Select.A.A.K.RightNull ∥₁
    right = Iso.fun ST.PathIdTrunc₀Iso null

module Pair = Parity.Pair f g product

module With (scale : GroupHom J.Y J.Y)
    (kill : (u : S₊∙ 34 →∙ S₊∙ 23) →
      isInKer scale (∣ σ 7 ∘∙ u ∣₂ A.· ∣ σ 7 ∘∙ u ∣₂)) where
  private
    test = compGroupHom read scale
    abstract
      vanishes : (u : S₊∙ 33 →∙ S₊∙ 22) → isInKer test ∣ (j ∘∙ f) ∘∙ u ∣₂
      vanishes u = cong (fst scale) (effect u) ∙ kill (suspMap 32 u)
    module V = Select.Given test vanishes right

  selected : fst J.Y
  selected = fst (V.selected against)

  abstract
    represents : T.∥ Σ[ x ∈ fst J.V ] Pair.B.Member x × (fst test x ≡ selected) ∥₁
    represents = snd (V.selected against)
