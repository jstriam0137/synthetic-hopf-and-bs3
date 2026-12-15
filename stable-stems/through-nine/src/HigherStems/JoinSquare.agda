{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.JoinSquare where

-- Self-joins of maps from an even sphere to an odd sphere have order
-- dividing two. The parity witnesses are explicit; no stable-stem
-- calculation or chosen generator is an input.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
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

module Square (n m e o : ℕ)
  (even : suc (suc n) · suc (suc n) ≡ e + e)
  (odd : suc (suc m) · suc (suc m) ≡ suc (o + o))
  (f : S₊ (suc (suc n)) → S₊ (suc (suc m))) where

  private
    a = suc (suc n)
    b = suc (suc m)
    module Source = Swap.Orientation.Even n e even
    module Target = Swap.Orientation.Odd m o odd
    back = sphere→Join a a

  join-map : join (S₊ a) (S₊ a) → join (S₊ b) (S₊ b)
  join-map (inl x) = inl (f x)
  join-map (inr y) = inr (f y)
  join-map (push x y i) = push (f x) (f y) i

  pointed : S₊∙ (suc (a + a)) →∙ S₊∙ (suc (b + b))
  pointed = join→Sphere b b ∘ join-map ∘ back , refl

  G = π'Gr (a + a) (S₊∙ (suc (b + b)))
  value : fst G
  value = ST.∣ pointed ∣₂

  private
    module G = GroupStr (snd G)
    natural : (z : join (S₊ a) (S₊ a)) →
      join-map (join-commFun z) ≡ join-commFun (join-map z)
    natural (inl x) = refl
    natural (inr y) = refl
    natural (push x y i) = refl

    abstract
      fixed : fst pointed ∘ invSphere' ≡ fst pointed
      fixed = funExt λ x →
        cong (join→Sphere b b ∘ join-map) (Source.inverse-swap x)
        ∙ cong (join→Sphere b b) (natural (back x))
        ∙ Target.swap (join-map (back x))

  abstract
    twice : pos 2 ℤ[ G ]· value ≡ G.1g
    twice = Reflection.On.twice (suc (n + a)) (m + b) pointed fixed
