{-# OPTIONS --safe --cubical --guardedness #-}
module ProjectedBinaryPair where

-- Recover two marked generators after projection from an elementary
-- abelian 2-group.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import StemSeven.TorsionTransfer using (Comm)
open import ThreeByThree using (Period)
import ProjectedBinarySplit as S
open IsGroupHom

C = ℤGroup/ 2
module At {A B G Y D : Group₀} (c : Comm G) (exp : (x : fst G) → Period 2 G x)
  (d : GroupHom G Y) (e : GroupEquiv S.C₆ Y)
  (r : GroupHom G D) (f : GroupHom B G) (z : GroupHom A G)
  (dead : (x : fst B) → isInKer d (fst f x))
  (lift : (x : fst G) → isInKer d x → isInIm f x)
  where

  L = DirProd C A
  P = DirProd C L
  Q = GroupEquiv P G
  u = GroupStr.1g (snd A)
  Marks : Q → Type₀
  Marks w = isInKer r (fst (fst w) ((1 , tt) , (0 , tt) , u))
    × isInKer r (fst (fst w) ((0 , tt) , (1 , tt) , u))
    × ((a : fst A) → fst (fst w) ((0 , tt) , (0 , tt) , a) ≡ fst z a)
  Data : GroupHom L G → Type₀
  Data k = isInjective k
    × ((x : fst L) → isInIm f (fst k x))
    × ((x : fst B) → isInIm k (fst f x))
    × isInKer r (fst k ((1 , tt) , u))
    × ((a : fst A) → fst k ((0 , tt) , a) ≡ fst z a)
  private
    module G = GroupStr (snd G)
    module Y = GroupStr (snd Y)
    module With (k : GroupHom L G) (p : Data k)
      (v : fst G) (w : fst d v ≡ fst (fst e) (3 , tt)) (t : isInKer r v) where
      abstract
        kill : (x : fst L) → isInKer d (fst k x)
        kill x = T.rec (Y.is-set _ _) (λ { (y , q) → cong (fst d) (sym q) ∙ dead y })
          (fst (snd p) x)
        exact : (x : fst G) → isInKer d x → isInIm k x
        exact x t = T.rec T.squash₁ (λ { (y , q) → subst (isInIm k) q (fst (snd (snd p)) y) })
          (lift x t)
      module U = S.At.With c d e v (exp v) w exp k (fst p) kill exact
      abstract
        result : Σ[ m ∈ Q ] Marks m
        result = U.chart , (cong (fst r) U.at-one ∙ t)
          , (cong (fst r) (U.at-zero ((1 , tt) , u)) ∙ fst (snd (snd (snd p))))
          , (λ x → U.at-zero ((0 , tt) , x) ∙ snd (snd (snd (snd p))) x)
  abstract
    obtain : T.∥ Σ[ k ∈ GroupHom L G ] Data k ∥₁ →
      T.∥ Σ[ v ∈ fst G ] Period 2 G v × (fst d v ≡ fst (fst e) (3 , tt)) × isInKer r v ∥₁ →
      T.∥ Σ[ m ∈ Q ] Marks m ∥₁
    obtain = T.map2 (λ k v → With.result (fst k) (snd k) (fst v) (fst (snd (snd v))) (snd (snd (snd v))))
