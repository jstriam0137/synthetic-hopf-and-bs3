{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OrderedEHP where

-- Exactness for the ordinary James boundary after adjunction. A
-- comparison on the bottom sphere gives a multiplication square
-- using mod-two acyclicity of its own fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import MultipleLift using (Divides; module By)
open import LoopDetection using (Mod)
import LoopCancellation
import NineJamesDetection as Detect
import LoopHopf
open IsGroupHom

module L = LoopHopf.Between (S₊∙ 2) (S₊∙ 4)

module At (h : L.James) (k : ℕ) where
  module F = π'LES h
  n = 2 + k
  A = π'Gr n (S₊∙ 3)
  B = π'Gr (2 + n) (S₊∙ 5)
  G = π'Gr (2 + n) (S₊∙ 3)
  D = π'Gr n F.fib
  H = L.H h (suc n)
  δ = compGroupHom (L.Target.down (suc n)) (F.B→fib n)
  p = compGroupHom (F.fib→A n) (L.Source.up n)
  private
    module U = L.Source (suc n)
    module V = L.Target (suc n)

  abstract
    image : (x : fst G) → isInKer δ (fst H x)
    image x = F.Im-A→B⊂Ker-B→fib n _ T.∣ fst U.down x , sym (Iso.ret (fst V.adj) _) ∣₁

    kernel : (v : fst B) → isInKer δ v → isInIm H v
    kernel v t = T.map (λ { (w , e) → fst U.up w ,
      cong (fst V.up) (cong (fst (F.A→B (suc n))) (Iso.ret (fst U.adj) w) ∙ e)
        ∙ Iso.sec (fst V.adj) v })
      (F.Ker-B→fib⊂Im-A→B n (fst V.down v) t)

    boundary : (v : fst B) → isInKer p (fst δ v)
    boundary v = cong (fst (L.Source.up n)) (F.Im-B→fib⊂Ker-fib→A n _
      T.∣ fst V.down v , refl ∣₁) ∙ pres1 (snd (L.Source.up n))

    exact : (x : fst D) → isInKer p x → isInIm δ x
    exact x t = T.map (λ { (w , e) → fst V.up w ,
      cong (fst (F.B→fib n)) (Iso.ret (fst V.adj) w) ∙ e })
      (F.Ker-fib→A⊂Im-B→fib n x
        (isoFunInjective (fst (L.Source.adj n)) _ _ (t ∙ sym (pres1 (snd (L.Source.up n))))))

  module Via (e : GroupEquiv A (π'Gr n (S₊∙ 2))) where
    b = GroupEquiv→GroupHom e
    q = compGroupHom b (suspMapπ'Hom {A = S₊∙ 2} n)

    module With (j : S₊∙ 2 →∙ F.fib) (triangle : (x : typ (S₊∙ 2)) →
      fst (fst j x) ≡ fst (toSuspPointed (S₊∙ 2)) x) where
      private module J = π'LES j
      i = compGroupHom b (J.A→B n)
      abstract
        read : (x : fst A) → fst p (fst i x) ≡ fst q x
        read x = sym (L.With.square h j triangle n (fst b x))

        divide : isConnected 4 (typ J.fib) → Mod 2 J.fib (suc n) → Divides 2 i
        divide c m = By.compose 2 b (J.A→B n) (By.equivalence 2 e)
          (By.Exact.square 2 (J.fib→A n) (J.A→B n) (J.B→fib (suc k))
            (J.Ker-A→B⊂Im-fib→A n) (J.Im-fib→A⊂Ker-A→B n)
            (J.Ker-B→fib⊂Im-A→B (suc k)) (J.Im-A→B⊂Ker-B→fib (suc k))
            (π'-comm (suc k) {A = S₊∙ 2}) (Detect.For.halves J.fib c k m)
            (LoopCancellation.For.cancel J.fib c k m))
