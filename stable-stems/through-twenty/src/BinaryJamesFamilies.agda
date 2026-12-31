{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryJamesFamilies where

-- Dyadic boundary classes lift across a comparison that divides by two.
-- A kernel bound for suspension thus supplies a family of Hopf values,
-- without computing the ambient homotopy group of the James fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_; _^_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Relation.Nullary using (EquivPresDiscrete)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms
open import StemThree.FiniteFamilyBound using (ImageBound; image-via; source-bound)
open import ThreeByThree using (send)
open import RelativeMultiple using (Killed)
open import MultipleLift using (Divides; module By)
open import LoopDetection using (Mod)
open import LoopHopf using (module Between)

open import BinaryKernelBound using () renaming (module At to Bound)
open import KernelLabels using (Reach; restricted)
open import FiniteKernelLift using (Family)
open import TorsionLifts using (combine)
import TorsionLifts as Torsion
import NineJamesDetection as Detect
import LoopCancellation
import BinaryReach
import BinaryJamesRange
import KernelFromLabels
open IsGroupHom

module At (X Y : Pointed₀) (h : Between.James X Y) (j : X →∙ π'LES.fib h)
  (tri : (x : typ X) → fst (fst j x) ≡ fst (Between.σ X Y) x)
  (k : ℕ) (c : isConnected 4 (typ (π'LES.fib j))) (high : Mod 2 (π'LES.fib j) (3 + k)) where
  module J = BinaryJamesRange.At X Y h j tri k c high
  module L = Between X Y using (module Source; H)
  module G = J.G
  module F = J.F
  module U = L.Source (3 + k)
  module V = J.V
  n = 2 + k
  A = π'Gr (4 + k) (Susp∙ (typ X))
  B = π'Gr (4 + k) (Susp∙ (typ Y))
  H = L.H h (3 + k)
  d = J.d
  i = J.i
  E = J.E
  module Kernel = Bound J.comm E using (BoundAt)

  abstract
    vanishes : (x : fst A) → isInKer d (fst H x)
    vanishes x = F.Im-A→B⊂Ker-B→fib n _ T.∣ fst U.down x , sym (Iso.ret (fst V.adj) _) ∣₁

    exact : (v : fst B) → isInKer d v → isInIm H v
    exact v t = T.map (λ { (w , e) → fst U.up w ,
      cong (fst V.up) (cong (fst (F.A→B (suc n))) (Iso.ret (fst U.adj) w) ∙ e)
        ∙ Iso.sec (fst V.adj) v })
      (F.Ker-B→fib⊂Im-A→B n (fst V.down v) t)

    divide : Divides 2 i
    divide = By.Exact.square 2 (G.fib→A n) (G.A→B n) (G.B→fib (suc k))
      (G.Ker-A→B⊂Im-fib→A n) (G.Im-fib→A⊂Ker-A→B n)
      (G.Ker-B→fib⊂Im-A→B (suc k)) (G.Im-A→B⊂Ker-B→fib (suc k))
      J.comm (Detect.For.halves G.fib c k high)
      (LoopCancellation.For.cancel G.fib c k high)

    power : (r : ℕ) → Divides (2 ^ suc r) i
    power zero = divide
    power (suc r) = combine i 2 (2 ^ suc r) divide (power r)

  module From (m l r : ℕ) (small : Kernel.BoundAt (suc m)) (period : Killed (2 ^ suc r) B) where
    private
      K = Ker (restricted J.comm E (suc r))
      read : K → fst (π'Gr n F.fib)
      read x = fst i (fst (fst x))

      abstract
        labels : ImageBound (suc m) (fst d)
        labels = image-via (fst d) read (λ v → T.map
          (λ { (x , t , p) → ((x , t) , J.U.square x
            ∙ cong (fst J.A.up) (cong (fst J.U.project) p ∙
              F.Im-B→fib⊂Ker-fib→A n _ T.∣ fst V.down v , refl ∣₁)
            ∙ pres1 (snd J.A.up)) , p })
          (Torsion.lift i _ (power r) (fst d v) (send {n = 2 ^ suc r} d v (period v))))
          (source-bound read (small (suc r)))

    abstract
      family : Fin (suc m · suc l) ≃ fst B → T.∥ Σ[ b ∈ ℕ ] Killed (suc b) A ∥₁ →
        T.∥ Σ[ v ∈ Family (suc l) (fst B) ] ((a : Fin (suc l)) → Reach H (fst v a)) ∥₁
      family e finite = T.map (λ s → let
        v , t = KernelFromLabels.At.family d m l
          (fst e , λ {x} {y} p → sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y)
          s (EquivPresDiscrete e discreteFin)
        in v , λ a → BinaryReach.lift (π'-comm (3 + k) {A = Susp∙ (typ X)})
          H (suc r) (fst v a) (period _) (exact _ (t a)) finite)
        (labels _ (fst e))
