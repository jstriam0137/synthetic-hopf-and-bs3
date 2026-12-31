{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SmashEven where

-- Transfer the obstruction for an even number of coordinate swaps
-- to the involution interchanging the factors of a smash product.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Data.Empty using (⊥)
open import CubicalCellSphere using (Cell; apply)
open import NormNaturality using (Involution; action; Intertwines; module Along)
import SmashNorm
import CellRecursor
import EvenSquareNorm as N
open import SmashCell using () renaming (module Ten to O)

module At (Y : Pointed₀) where
  module A = N.At Y
  module S = SmashNorm.At O.A∙ Y
  private
    module Q = SmashNorm.Pre O.collapse (pt S.P∙) Y
    open O using (B; B∙; z; b; swap; twice; writeB)
    M = B∙ →∙ Y

    reverse : M → M
    reverse (g , p) = (λ x → g (swap x)) , p

    reflected : (g : M) → reverse (reverse g) ≡ g
    reflected (g , p) i = (λ x → g (twice x i)) , p

    orbit : Involution M
    orbit = action reverse reflected

    bridge : Intertwines orbit S.orbit Q.restrict
    Intertwines.e bridge (g , p) i = (λ a → g (O.intertwine a (~ i))) , p
    Intertwines.c bridge (g , p) i j = (λ a → g (O.coherence a (~ j) (~ i))) , p

    write : {T : Type₀} (x : T) → Cell 19 x → B∙ →∙ (T , x)
    write x c = writeB x c , refl

    abstract
      unique : {T : Type₀} (g : B → T) → write (g z) (apply 19 g b) ≡ (g , refl)
      unique g i = (λ x → go x i) , refl
        where
        go : (x : B) → writeB (g z) (apply 19 g b) x ≡ g x
        go z = refl
        go (b r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) = refl

      good : isEquiv (write (pt Y))
      good = CellRecursor.At.good B∙ (typ Y) (Cell 19) write
        (λ g → apply 19 g b) unique (λ _ _ → refl) (pt Y)

    raw : Involution A.Z
    raw = action A.swap (λ _ → refl)

    e : (w : A.Z) (x : B) → writeB (pt Y) w (swap x) ≡ writeB (pt Y) (A.swap w) x
    e w z = refl
    e w (b r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) = refl

    c : (w : A.Z) (x : B) → Square (e w (swap x)) refl
      (cong (writeB (pt Y) w) (twice x)) (e (A.swap w) x)
    c w z = refl
    c w (b r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) = refl

    cells : Intertwines raw orbit (write (pt Y))
    Intertwines.e cells w i = (λ x → e w x i) , refl
    Intertwines.c cells w i j = (λ x → c w x i j) , refl

  abstract
    detect : Σ[ u ∈ A.Z ] (N.Zero A.swap u refl → ⊥) → Involution.Witness S.orbit
    detect (u , n) = Along.reflect bridge (Q.good (isoToIsEquiv O.comparison))
      (Along.reflect cells good (u , A.connected u , λ p → n (A.connected u , p)))
