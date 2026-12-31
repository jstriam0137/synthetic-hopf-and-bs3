{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarSuspension where

-- Compare the unstable and stable Toda brackets, including the
-- sign from the odd number of suspensions. Work at the level of
-- classes for the doubled middle factor.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SuspensionComposition using (S; iterate; raise)
open import SpectrumDescent using (outer)
open import ReadSuspensions using (on-map)
open import DoubledCone using (module LevelAt)
open import StableStems.Range using (module Stem)
open import SuspensionThrough using (split)
import IndexedSuspensions as I
import StableTodaLift
import TodaIndeterminacy
import HigherStems.Toda as Br
open IsGroupHom

up = outer 33 16 29
early = iterate 34 16 3
late = fst (Stem.stabilize 18 26)
module V = GroupStr (snd (Stem.G 18 26))

abstract
  compare : (m d k : ℕ) (x : π' (suc (suc m)) (S d)) →
    I.Classes.pack (k + suc m) (k + d) (fst (iterate (suc m) d k) x) ≡
      I.Classes.pack (suc (k + m)) (k + d) (fst (outer m d k) x)
  compare m d zero x = refl
  compare m d (suc k) x = cong I.Classes.step (compare m d k x)

  through : (x : fst (π'Gr 34 (S 16))) → fst up x ≡ fst late (fst early x)
  through x = I.Classes.unpack 63 45 (fst up x) (fst late (fst early x))
    (sym (compare 33 16 29 x) ∙ split 34 16 3 26 x ∙ sym (I.through 18 0 26 (fst early x)))

module For (σ : S 14 →∙ S 7) (ν : S 6 →∙ S 3) where
  f = raise 14 7 9 σ
  g = raise 14 7 16 σ
  a = g ∘∙ LevelAt.two 29
  h = raise 6 3 27 ν
  F = raise 14 7 38 σ
  G = raise 14 7 45 σ
  b = G ∘∙ LevelAt.two 58
  H = raise 6 3 56 ν
  module A = TodaIndeterminacy.Spheres f a h
  module B = TodaIndeterminacy.Spheres F b H
  private
    module R = StableTodaLift.Raise f a h
    module W = GroupStr (snd (π'Gr 59 (S 52)))
    s = iterate 30 23 29
    abstract
      first : raise 23 16 29 f ≡ F
      first = sym (I.Maps.unpack 52 45 F (raise 23 16 29 f) (I.combine 14 7 9 29 σ))

      last : raise 33 30 29 h ≡ H
      last = sym (I.Maps.unpack 62 59 H (raise 33 30 29 h) (I.combine 6 3 27 29 ν))

      sigma : fst s ∣ g ∣₂ ≡ ∣ G ∣₂
      sigma = on-map 30 23 29 g ∙ cong ∣_∣₂
        (sym (I.Maps.unpack 59 52 G (raise 30 23 29 g) (I.combine 14 7 16 29 σ)))

      middle : T.∥ raise 30 23 29 a ≡ b ∥₁
      middle = Iso.fun ST.PathIdTrunc₀Iso
        (sym (on-map 30 23 29 a) ∙ cong (fst s) (cong ∣_∣₂ (LevelAt.double 29 g))
          ∙ pres· (snd s) ∣ g ∣₂ ∣ g ∣₂ ∙ cong₂ W._·_ sigma sigma
          ∙ cong ∣_∣₂ (sym (LevelAt.double 58 G)))

  abstract
    send : (x : fst (π'Gr 34 (S 16))) → A.Triple.InBracket x →
      R.Br.Member 29 (V.inv (fst up x))
    send x m = R.odd 14 x (transport (A.agree x) m)

    transport-member : {f₀ f₁ : S 52 →∙ S 45} {g₀ g₁ : S 59 →∙ S 52} {h₀ h₁ : S 62 →∙ S 59}
      {x y : fst (Stem.G 18 26)} → f₀ ≡ f₁ → T.∥ g₀ ≡ g₁ ∥₁ → h₀ ≡ h₁ → x ≡ y →
      Br.Bracket.Member f₀ g₀ h₀ x → Br.Bracket.Member f₁ g₁ h₁ y
    transport-member p q r s m = T.rec T.squash₁ (λ u →
      transport (λ i → Br.Bracket.Member (p i) (u i) (r i) (s i)) m) q

    member : (x : fst (π'Gr 34 (S 16))) → A.Triple.InBracket x →
      B.Triple.InBracket (V.inv (fst late (fst early x)))
    member x m = transport (sym (B.agree (V.inv (fst late (fst early x)))))
      (transport-member {raise 23 16 29 f} {F} {raise 30 23 29 a} {b} {raise 33 30 29 h} {H}
        {V.inv (fst up x)} {V.inv (fst late (fst early x))}
        first middle last (cong V.inv (through x)) (send x m))
