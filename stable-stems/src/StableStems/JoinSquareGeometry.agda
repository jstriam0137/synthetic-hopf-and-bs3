{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.JoinSquareGeometry where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication
open import Cubical.HITs.Join using (join; inl; inr; push; join-commFun)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import StableStems.JoinSwap as Swap
import StableStems.ReflectionTorsion as Reflection

private
  module Source = Swap.Orientation.Even 6 32 refl
  module Target = Swap.Orientation.Odd 3 12 refl
  back = sphere→Join 8 8

module Square (f : S₊ 8 → S₊ 5) where
  join-map : join (S₊ 8) (S₊ 8) → join (S₊ 5) (S₊ 5)
  join-map (inl a) = inl (f a)
  join-map (inr b) = inr (f b)
  join-map (push a b i) = push (f a) (f b) i

  pointed : S₊∙ 17 →∙ S₊∙ 11
  pointed = join→Sphere 5 5 ∘ join-map ∘ back , refl

  private
    natural : (z : join (S₊ 8) (S₊ 8)) → join-map (join-commFun z) ≡ join-commFun (join-map z)
    natural (inl a) = refl
    natural (inr b) = refl
    natural (push a b i) = refl
    G = π'Gr 16 (S₊∙ 11)
    module G = GroupStr (snd G)
    y = ST.∣ pointed ∣₂

    abstract
      fixed : fst pointed ∘ invSphere' ≡ fst pointed
      fixed = funExt λ x → cong (join→Sphere 5 5 ∘ join-map) (Source.inverse-swap x)
        ∙ cong (join→Sphere 5 5) (natural (back x)) ∙ Target.swap (join-map (back x))

  twice : pos 2 ℤ[ G ]· y ≡ G.1g
  twice = Reflection.On.twice 15 8 pointed fixed
