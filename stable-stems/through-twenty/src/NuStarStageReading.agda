{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarStageReading where

-- Transport the chosen James-stage bracket by adjunction, then move
-- the factor of two back into the middle map.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Base using (GroupStr)

private module DoubledStageRead where
  -- Adjunction carries the bracket in J₂(S¹⁵) to the usual bracket on
  -- S¹⁶, moving the scalar from the first to the second factor.
  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp.Base using (suspFun∙)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣ)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import DoubledCone using (module LevelAt)
  open import SuspendedClasses using (normalize)
  import StemSeven.JamesStage as Stage
  import HigherStems.Toda as Toda
  import HigherStems.TodaNaturality as Natural
  import TodaAdjunction
  import TodaIndeterminacy
  import TodaFirstFactor
  import SuspensionDoubling
  open IsGroupHom

  module At (a : S₊∙ 22 →∙ S₊∙ 15) (b : S₊∙ 28 →∙ S₊∙ 21)
      (h : S₊∙ 32 →∙ S₊∙ 29) where
    module M = Stage.At 13 using (module InDegree; bottom; read; stage)
    f = a ∘∙ LevelAt.two 20
    g = suspMap 27 b
    j = M.bottom
    read = M.InDegree.realize 32
    module J where
      V = π'Gr 32 M.stage
      Y = π'Gr 33 (S₊∙ 16)
    module Pair = Toda.Bracket (j ∘∙ f) g h using (Member)
    module A = GroupStr (snd J.Y)

    l = suspMap 21 a
    r = suspMap 31 h
    s = suspMap 28 g
    module P = Natural.Post M.read (j ∘∙ f) g h using (member)
    module Adj = TodaAdjunction.On {a = 31} {b = 28} {c = 21} (S₊∙ 15)
      (M.read ∘∙ (j ∘∙ f)) g h (l ∘∙ LevelAt.two 21) s r using (send)
    module F = TodaFirstFactor.At l (LevelAt.two 21) s r using (module R; include)
    S = suspMapπ'Hom {A = S₊∙ 15} 21

    abstract
      bottom : ∣ botᵣ {A = S₊∙ 15} 22 (M.read ∘∙ (j ∘∙ f)) ∣₂ ≡ ∣ l ∘∙ LevelAt.two 21 ∣₂
      bottom = M.InDegree.realize-bottom 21 ∣ f ∣₂
        ∙ cong (fst S) (cong ∣_∣₂ (LevelAt.double 20 a))
        ∙ pres· (snd S) ∣ a ∣₂ ∣ a ∣₂
        ∙ cong ∣_∣₂ (sym (LevelAt.double 21 l))

      middle : ∣ suspFun∙ (fst g) ∣₂ ≡ ∣ s ∣₂
      middle = cong ∣_∣₂ (normalize 28 g)

      last : ∣ suspFun∙ (fst h) ∣₂ ≡ ∣ r ∣₂
      last = cong ∣_∣₂ (normalize 31 h)

      slide : LevelAt.two 21 ∘∙ s ≡ s ∘∙ LevelAt.two 28
      slide = SuspensionDoubling.At.Along.action (S₊∙ 22) 28 g ∙ sym (LevelAt.double 28 s)

      into : (x : fst J.V) → Pair.Member x → F.R.Member (A.inv (fst read x))
      into x m = F.include _ (Adj.send bottom middle last (fst (π'∘∙Hom 32 M.read) x) (P.member x m))

    module Target (u : S₊∙ 23 →∙ S₊∙ 16) (v : S₊∙ 30 →∙ S₊∙ 23)
        (w : S₊∙ 33 →∙ S₊∙ 30) where
      module I = TodaIndeterminacy.Spheres u (v ∘∙ LevelAt.two 28) w using (module Triple; agree)
      abstract
        send : l ≡ u → s ≡ v → r ≡ w → (x : fst J.V) → Pair.Member x →
          I.Triple.InBracket (A.inv (fst read x))
        send p q t x m = transport (sym (I.agree y))
          (transport (λ i → Toda.Bracket.Member (p i) (path i) (t i) y) (into x m))
          where
          path : LevelAt.two 21 ∘∙ s ≡ v ∘∙ LevelAt.two 28
          path = slide ∙ cong (_∘∙ LevelAt.two 28) q
          y : fst J.Y
          y = A.inv (fst read x)

open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (ν)
open import NuStarStageParity using (module J; read)
open import NuStarStageValue using (module Pair)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (raise)
import HopfWitnesses as W
import NuStarPrecursor as Low

abstract
  sigma : (k : ℕ) → σ k ≡ raise 14 7 (suc k) W.σ
  sigma zero = refl
  sigma (suc k) = cong (suspMap (Stem.index 7 k)) (sigma k)

  nu : (k : ℕ) → ν k ≡ raise 6 3 (suc k) W.ν
  nu zero = refl
  nu (suc k) = cong (suspMap (Stem.index 3 k)) (nu k)

private
  module A = GroupStr (snd J.Y)
  module F = DoubledStageRead.At (σ 6) (σ 12) (ν 24) using (module Target; l; r; s)
  module Tgt = F.Target Low.σ₁₆ Low.σ₂₃ Low.ν₃₀ using (send)
  abstract
    first : F.l ≡ Low.σ₁₆
    first = sigma 7

    second : F.s ≡ Low.σ₂₃
    second = sigma 14

    last : F.r ≡ Low.ν₃₀
    last = nu 25

abstract
  bracket : (x : fst J.V) → Pair.B.Member x → Low.InBracket (A.inv (fst read x))
  bracket = Tgt.send first second last
