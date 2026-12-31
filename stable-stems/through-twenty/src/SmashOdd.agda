{-# OPTIONS --safe --cubical --guardedness #-}
module SmashOdd where

open import Cubical.Foundations.Prelude

private module OddSquareNorm where
  -- The norm of any descent homotopy for a 17-block swap vanishes.
  -- Four swaps at a time are removed by canceling conjugate pairs.

  open import Cubical.Foundations.Pointed using (Pointed₀; pt)
  open import CubicalCellSphere using (Cell)
  import CancelTurns as D

  open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
  import LoopTranspose
  import ReflectionNorm

  import FourSwaps

  open D using (_⊕_)

  module Lone (X : Pointed₀) where
    module A = LoopTranspose.At (Ω X) using (D; flip; normalize; unchanged)
    module B = ReflectionNorm.At X using (cancel)

    abstract
      cancel : (z : A.D) (p : A.flip z ≡ z) → cong A.flip p ⊕ p ≡ refl
      cancel z p = D.project A.normalize (funExt A.unchanged) (cong A.flip p) p
        (B.cancel (cong A.normalize p))

  module At (X : Pointed₀) where
    Z = Cell 33 (pt X)
    private
      module A = FourSwaps.Cases.Swap₁₇ X using (T; descend; join)
      module B = FourSwaps.Cases.Swap₁₃ ((Ω^ 8) X) using (T; descend; join)
      module C = FourSwaps.Cases.Swap₉ ((Ω^ 16) X) using (T; descend; join)
      module E = FourSwaps.Cases.Swap₅ ((Ω^ 24) X) using (T; descend; join)
      module F = Lone ((Ω^ 31) X) using (cancel)

      first : (z : Z) (p : E.T z ≡ z) → cong E.T p ⊕ p ≡ refl
      first z p = E.descend z p ⊕ F.cancel z (sym (E.join z) ⊕ p)

      second : (z : Z) (p : C.T z ≡ z) → cong C.T p ⊕ p ≡ refl
      second z p = C.descend z p ⊕ first z (sym (C.join z) ⊕ p)

      third : (z : Z) (p : B.T z ≡ z) → cong B.T p ⊕ p ≡ refl
      third z p = B.descend z p ⊕ second z (sym (B.join z) ⊕ p)

      final : (z : Z) (p : A.T z ≡ z) → cong A.T p ⊕ p ≡ refl
      final z p = A.descend z p ⊕ third z (sym (A.join z) ⊕ p)

      weave separate : Z → Z
      weave z r1 s1 r2 s2 r3 s3 r4 s4 r5 s5 r6 s6 r7 s7 r8 s8 r9 s9 r10 s10 r11 s11 r12 s12 r13 s13 r14 s14 r15 s15 r16 s16 r17 s17 = z r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17
      separate z r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 = z r1 s1 r2 s2 r3 s3 r4 s4 r5 s5 r6 s6 r7 s7 r8 s8 r9 s9 r10 s10 r11 s11 r12 s12 r13 s13 r14 s14 r15 s15 r16 s16 r17 s17

    swap : Z → Z
    swap z r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 = z s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17

    abstract
      cancel : (z : Z) (p : swap z ≡ z) → cong swap p ⊕ p ≡ refl
      cancel z p = sym (D.distribute separate (cong A.T q) q)
        ⊕ cong (cong separate) (final (weave z) q)
        where
        q : A.T (weave z) ≡ weave z
        q = cong weave p

open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import CubicalCellSphere using (Cell; apply)
open import NormNaturality using (Involution; action; Intertwines; compare; module Along)
import SmashNorm
import CellRecursor

open import SmashCell using () renaming (module Seventeen to O)

module At (Y : Pointed₀) where
  module A = OddSquareNorm.At Y
  module S = SmashNorm.At O.A∙ Y
  private
    module Q = SmashNorm.Pre O.collapse (pt S.P∙) Y using (good; restrict)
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

    write : {T : Type₀} (x : T) → Cell 33 x → B∙ →∙ (T , x)
    write x c = writeB x c , refl

    abstract
      unique : {T : Type₀} (g : B → T) → write (g z) (apply 33 g b) ≡ (g , refl)
      unique g i = (λ x → go x i) , refl
        where
        go : (x : B) → writeB (g z) (apply 33 g b) x ≡ g x
        go z = refl
        go (b r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17) = refl

      good : isEquiv (write (pt Y))
      good = CellRecursor.At.good B∙ (typ Y) (Cell 33) write
        (λ g → apply 33 g b) unique (λ _ _ → refl) (pt Y)

    raw : Involution A.Z
    raw = action A.swap (λ _ → refl)

    e : (w : A.Z) (x : B) → writeB (pt Y) w (swap x) ≡ writeB (pt Y) (A.swap w) x
    e w z = refl
    e w (b r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17) = refl

    c : (w : A.Z) (x : B) → Square (e w (swap x)) refl
      (cong (writeB (pt Y) w) (twice x)) (e (A.swap w) x)
    c w z = refl
    c w (b r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17) = refl

    cells : Intertwines raw orbit (write (pt Y))
    Intertwines.e cells w i = (λ x → e w x i) , refl
    Intertwines.c cells w i j = (λ x → c w x i j) , refl

  abstract
    clear : (g : S.M) → Involution.Clear S.orbit g
    clear = Along.all bridge (Q.good (isoToIsEquiv O.comparison)) (Along.all cells good A.cancel)
