{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicFibre where

-- The two-letter stage detects the fibre of H₃ on ΩS³ at the
-- prime three. Its map has a mod-3 acyclic fibre through degree 20.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import StemSeven.MooreJamesCell using (module Read; module J₂)
open import JamesLowDimension using (dim-stage₂)
open import ThirdCubicInvariant using (James; Agreement; pairs)
open import ThirdCubicExtension using (U; V; word; dimension)
open import GeneratedRestriction using (module On)
open import FibreCohomology using (Acyclic; down; fibre)
open import LoopDetection using (Mod; Killed)
open import MultipleLift using (Divides; module By)
import DivisibleExtension
open import ThreeByThree using (Reflects)
open import RelativeMultiple using (Divisible)
import MultipleDetection
import ThirdCubicColumns

M = J₂.Stage.𝕁 2

read : M → U
read = fst Read.∞≃Ω ∘ J₂.Stage.inl∞ 2 (sphereConnected 2) 2

abstract
  connected : isConnectedFun 6 read
  connected = isConnectedComp _ _ 6 (isEquiv→isConnected _ (snd Read.∞≃Ω) 6)
    (J₂.Stage.isConnectedInl 2 (sphereConnected 2) 2)

  high : isConnected 7 V
  high = isConnectedPath 7 (sphereConnected 7) _ _

Over : James → Type₀
Over h = (m : M) → fst h (read m) ≡ refl

abstract
  section : (h : James) → T.∥ Over h ∥₁
  section h = dim-stage₂ (λ m → fst h (read m) ≡ refl)
    (λ _ → isConnectedSubtr 5 1 (isConnectedPath 6 high _ _))

private
  module Range {X : Pointed₀} (c : isConnected 4 (typ X)) (a : Mod 3 X 20) where
    module D = MultipleDetection.By.On 3 X c
    private
      abstract
        bound : (r s : ℕ) → r + s ≡ 20 → Mod 3 X s
        bound zero s e = subst (Mod 3 X) (sym e) a
        bound (suc r) s e A t = down A s (bound r (suc s)
          (Cubical.Data.Nat.+-suc r s ∙ e) A t)

    abstract
      vanishing : (n r : ℕ) → r + (4 + n) ≡ 20 →
        isContr (fst (Cubical.Homotopy.Group.Base.π'Gr (suc n) D.L.W))
      vanishing n r e = D.vanishing (suc n) (bound r (4 + n) e)

module At (h : James) (a : Agreement h) (s : Over h) where
  module F = π'LES h
  i : M → typ F.fib
  i m = read m , s m

  abstract
    projection : isConnectedFun 6 (λ (z : typ F.fib) → fst z)
    projection x = isConnectedRetractFromIso 6
      (invIso (fiberProjIso _ (λ x → fst h x ≡ refl) x))
      (isConnectedPath 6 high _ _)

    simple : isConnected 3 (typ F.fib)
    simple = connectedFunPresConnected 3 {f = fst}
      (isConnectedPath 3 (sphereConnected 3) _ _) (isConnectedFunSubtr 3 3 _ projection)

    covers : isConnectedFun 5 i
    covers = isConnectedFunCancel' i fst 5 projection (isConnectedFunSubtr 5 1 _ connected)

    full₂₀ : (v : typ F.fib) (A : AbGroup ℓ-zero) → Killed 3 (AbGroup→Group A) →
      Acyclic (fiber i v) A 20
    full₂₀ v A k = T.rec (Cubical.Foundations.Equiv.isPropIsEquiv _)
      (λ { (p , q) → fibre i simple A 20 (isEquiv→isEmbedding
        (On.restriction (word p) (fst h) refl i (isConnectedSubtr 6 1 high) connected
          dim-stage₂ dimension A 18 (ThirdCubicColumns.On.through-twenty-two p q h a A k))) v }) pairs

    full : (v : typ F.fib) (A : AbGroup ℓ-zero) → Killed 3 (AbGroup→Group A) →
      Acyclic (fiber i v) A 19
    full v A k = down A 19 (full₂₀ v A k)

    through : (v : typ F.fib) (A : AbGroup ℓ-zero) → Killed 3 (AbGroup→Group A) →
      Acyclic (fiber i v) A 17
    through v A k = down A 17 (down A 18 (full v A k))

    acyclic : (v : typ F.fib) (A : AbGroup ℓ-zero) → Killed 3 (AbGroup→Group A) →
      Acyclic (fiber i v) A 16
    acyclic v A k = down A 16 (through v A k)

  module Mark (m : M) (b : i m ≡ pt F.fib) where
    T₀ : Pointed₀
    T₀ = M , m
    j : T₀ →∙ F.fib
    j = i , b
    module Q = π'LES j
    private
      module R = Range {X = Q.fib} (isConnectedSubtr 4 1 (covers (pt F.fib)))
        (full₂₀ (pt F.fib))
      module H = R.D

    abstract
      divides₂₀ : (n r : ℕ) → r + (4 + n) ≡ 20 → Divides 3 (π'∘∙Hom (3 + n) j)
      divides₂₀ n r e = D.square (H.L.At.divide (suc n) z) (H.L.At.cancel n z)
        where
        module D = By.Exact 3 (Q.fib→A (3 + n)) (Q.A→B (3 + n)) (Q.B→fib (2 + n))
          (Q.Ker-A→B⊂Im-fib→A (3 + n)) (Q.Im-fib→A⊂Ker-A→B (3 + n))
          (Q.Ker-B→fib⊂Im-A→B (2 + n)) (Q.Im-A→B⊂Ker-B→fib (2 + n))
          (π'-comm (2 + n) {A = T₀})
        z : isContr (fst (Cubical.Homotopy.Group.Base.π'Gr (suc n) H.L.W))
        z = R.vanishing n r e

      divides-full : (n r : ℕ) → r + (4 + n) ≡ 19 → Divides 3 (π'∘∙Hom (3 + n) j)
      divides-full n r e = divides₂₀ n (suc r) (cong suc e)

      divides-through : (n r : ℕ) → r + (4 + n) ≡ 17 → Divides 3 (π'∘∙Hom (3 + n) j)
      divides-through n r e = divides-full n (suc (suc r)) (cong (λ x → suc (suc x)) e)

      divides : (n r : ℕ) → r + (4 + n) ≡ 16 → Divides 3 (π'∘∙Hom (3 + n) j)
      divides n r e = divides-through n (suc r) (cong suc e)

      upgrade : Divisible 3 (π'Gr 16 T₀) → Reflects 3 (Q.A→B 15) → Divisible 3 (π'Gr 16 F.fib)
      upgrade left = DivisibleExtension.At.divide 3 (Q.A→B 16) (Q.B→fib 15)
        (Q.fib→A 15) (Q.A→B 15) (π'-comm 15 {A = F.fib}) (Q.Ker-B→fib⊂Im-A→B 15)
        (Q.Im-B→fib⊂Ker-fib→A 15) (Q.Ker-fib→A⊂Im-B→fib 15) (Q.Im-fib→A⊂Ker-A→B 15)
        left (H.L.At.divide 13 (R.vanishing 12 4 refl))
