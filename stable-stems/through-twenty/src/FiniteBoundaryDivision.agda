{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteBoundaryDivision where

-- Dividing the double-suspension boundary using a finite coefficient
-- test in the last degree. The two adjacent terms on the target
-- side need only be finitely generated.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import PrimaryVanishing using (Free)
open import GeneratedFrames using (Generated)
open import FiniteSurjections using (Covered)
open import RelativeMultiple using (Divisible)
open import LoopDetection using (Mod)
open import FiniteCoefficientDetection using (Test)
open import DivisibleExtension using (quotient)
import BoundedImageSequence as Exact
import AdditiveAdjunction
import FiniteCoefficientDetection as Check
open IsGroupHom

Ab : ℕ → Pointed₀ → AbGroup ℓ-zero
Ab j X = Group→AbGroup (π'Gr (suc j) X) (π'-comm j {A = X})

module At {X B : Pointed₀} (f : X →∙ B) (k n : ℕ)
    (g₀ : Generated (Ab (2 + n) B)) (g₁ : Generated (Ab (3 + n) B))
    (p : Free (2 + k) (π'Gr (2 + n) X))
    (q : Divisible (2 + k) (π'Gr (3 + n) X))
    (h : Divisible (2 + k) (π'Gr (3 + n) B))
    (b : Free (2 + k) (π'Gr (3 + n) B)) where
  module Q = π'LES f
  open Q using (fib)
  m = 2 + k

  abstract
    previous : Free m (π'Gr (2 + n) fib)
    previous = Exact.At.free m {V = Ab (2 + n) B} (Q.B→fib (2 + n)) (Q.fib→A (2 + n))
      (Q.Ker-fib→A⊂Im-B→fib (2 + n)) g₀ h p

  module Along {Y : Pointed₀} (τ : fib →∙ Y) (conn : isConnected 4 (typ (π'LES.fib τ)))
    (bottom : isContr (fst (π'Gr (3 + n) Y))) (top : isContr (fst (π'Gr (4 + n) Y))) where
    module L = π'LES τ
    V = L.fib
    private
      i = L.fib→A (2 + n)
      j = L.fib→A (3 + n)
      abstract
        inject : (r : ℕ) → isContr (fst (π'Gr (suc r) Y)) → isInjective (L.fib→A r)
        inject r z x t = T.rec (S.squash₂ _ _) (λ { (v , e) →
          sym e ∙ cong (fst (L.B→fib r)) (isContr→isProp z _ _) ∙ pres1 (snd (L.B→fib r)) })
          (L.Ker-fib→A⊂Im-B→fib r x t)

        liftable : isSurjective j
        liftable x = L.Ker-A→B⊂Im-fib→A (3 + n) x (isContr→isProp bottom _ _)

        free : Free m (π'Gr (2 + n) V)
        free x t = inject (2 + n) bottom x (previous _
          (sym (homPresℤ· i x (pos m)) ∙ cong (fst i) t ∙ pres1 (snd i)))

      module A = Check.By.On.At m V conn n free
      e = BijectionIsoToGroupEquiv (bijIso j (inject (3 + n) top) liftable)
      r = AdditiveAdjunction.On.At.adj V (2 + n)
      d = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e))
        (compGroupHom (GroupIso→GroupHom r) A.d)

      abstract
        onto : isSurjective d
        onto y = T.map (λ { (x , p) → let u = Iso.inv (fst r) x in
          fst j u , cong (fst A.d) (cong (Iso.fun (fst r))
            (Cubical.Foundations.Equiv.retEq (fst e) u) ∙ Iso.sec (fst r) x) ∙ p }) (A.sur y)

        small : Covered (fst A.M)
        small = Exact.Cover.covered k {V = Ab (3 + n) B}
          (Q.B→fib (3 + n)) (Q.fib→A (3 + n)) (Q.A→B (3 + n))
          (Q.Ker-fib→A⊂Im-B→fib (3 + n)) (Q.Im-fib→A⊂Ker-A→B (3 + n))
          (Q.Ker-A→B⊂Im-fib→A (3 + n)) g₁ d onto A.kill q b

    abstract
      divide : Mod m V (3 + n) → Test m V (4 + n) → Divisible m (π'Gr (3 + n) fib)
      divide a t = quotient m j liftable (A.divide a t small)
