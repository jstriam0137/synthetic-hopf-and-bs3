{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthCubicFibre where

-- The two-letter stage detects the fibre of H₃ on ΩS⁵ at the
-- prime three. Its map has a mod-3 acyclic fibre through degree 25.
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
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import StemSeven.JamesReading using (module M)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Truncation as Tr
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import FifthCubicInvariant using (James; Agreement; pairs)
open import FifthCubicExtension using (U; V; word; dimension)
open import GeneratedRange using (module On)
open import FibreCohomology using (Acyclic; down; fibre)
open import LoopDetection using (Mod; Killed)
open import MultipleLift using (Divides; module By)
import MultipleDetection
import FifthCubicColumns

Stage = typ M.stage

read : Stage → U
read = fst M.read

abstract
  dim-stage₂ : Dim.Dimension ℓ-zero 8 Stage
  dim-stage₂ = Dim.pushout 7 (λ _ → tt) (fold⋁ ∘ M.J₂.W)
    (Dim.along-equiv (isoToEquiv (invIso (IsoSphereJoin 3 3))) (Dim.sphere 7))
    (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken
      (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken Dim.unit))))))))
    (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.sphere 4)))))

  connected : isConnectedFun 10 read
  connected = isConnectedFunSubtr 10 2 _ M.read-connected

  high : isConnected 13 V
  high = isConnectedPath 13 (sphereConnected 13) _ _

Over : James → Type₀
Over h = (m : Stage) → fst h (read m) ≡ refl

abstract
  section : (h : James) → T.∥ Over h ∥₁
  section h = dim-stage₂ (λ m → fst h (read m) ≡ refl)
    (λ _ → isConnectedSubtr 9 3 (isConnectedPath 12 high _ _))

private
  module Range {X : Pointed₀} (c : isConnected 4 (typ X)) (a : Mod 3 X 25) where
    module D = MultipleDetection.By.On 3 X c
    private
      abstract
        bound : (r s : ℕ) → r + s ≡ 25 → Mod 3 X s
        bound zero s e = subst (Mod 3 X) (sym e) a
        bound (suc r) s e A t = down A s (bound r (suc s)
          (Cubical.Data.Nat.+-suc r s ∙ e) A t)

    abstract
      vanishing : (n r : ℕ) → r + (4 + n) ≡ 25 →
        isContr (fst (Cubical.Homotopy.Group.Base.π'Gr (suc n) D.L.W))
      vanishing n r e = D.vanishing (suc n) (bound r (4 + n) e)

module At (h : James) (a : Agreement h) (s : Over h) where
  module F = π'LES h
  i : Stage → typ F.fib
  i m = read m , s m

  abstract
    projection : isConnectedFun 6 (λ (z : typ F.fib) → fst z)
    projection x = isConnectedRetractFromIso 6
      (invIso (fiberProjIso _ (λ x → fst h x ≡ refl) x))
      (isConnectedSubtr 6 6 (isConnectedPath 12 high _ _))

    simple : isConnected 3 (typ F.fib)
    simple = connectedFunPresConnected 3 {f = fst}
      (isConnectedSubtr 3 2 (isConnectedPath 5 (sphereConnected 5) _ _)) (isConnectedFunSubtr 3 3 _ projection)

    covers : isConnectedFun 5 i
    covers = isConnectedFunCancel' i fst 5 projection (isConnectedFunSubtr 5 5 _ connected)

    full₂₅ : (v : typ F.fib) (A : AbGroup ℓ-zero) → Killed 3 (AbGroup→Group A) →
      Acyclic (fiber i v) A 25
    full₂₅ v A k = T.rec (Cubical.Foundations.Equiv.isPropIsEquiv _)
      (λ { (p , q) → fibre i simple A 25 (isEquiv→isEmbedding
        (On.restriction 7 (word p) (fst h) refl i (isConnectedSubtr 10 3 high) connected
          dim-stage₂ dimension A 19 (FifthCubicColumns.On.through-twenty-seven p q h a A k))) v }) pairs

    full₂₂ : (v : typ F.fib) (A : AbGroup ℓ-zero) → Killed 3 (AbGroup→Group A) →
      Acyclic (fiber i v) A 22
    full₂₂ v A k = down A 22 (down A 23 (down A 24 (full₂₅ v A k)))

    full : (v : typ F.fib) (A : AbGroup ℓ-zero) → Killed 3 (AbGroup→Group A) →
      Acyclic (fiber i v) A 21
    full v A k = down A 21 (full₂₂ v A k)

    through : (v : typ F.fib) (A : AbGroup ℓ-zero) → Killed 3 (AbGroup→Group A) →
      Acyclic (fiber i v) A 19
    through v A k = down A 19 (down A 20 (full v A k))

    acyclic : (v : typ F.fib) (A : AbGroup ℓ-zero) → Killed 3 (AbGroup→Group A) →
      Acyclic (fiber i v) A 18
    acyclic v A k = down A 18 (through v A k)

  module Mark (m : Stage) (b : i m ≡ pt F.fib) where
    T₀ : Pointed₀
    T₀ = Stage , m
    j : T₀ →∙ F.fib
    j = i , b
    module Q = π'LES j
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import Cubical.Data.Int.Base using (pos)
    private
      module R = Range {X = Q.fib} (isConnectedSubtr 4 1 (covers (pt F.fib)))
        (full₂₅ (pt F.fib))
      module H = R.D

    abstract
      divides-range : (n r : ℕ) → r + (4 + n) ≡ 25 → Divides 3 (π'∘∙Hom (3 + n) j)
      divides-range n r e = D.square (H.L.At.divide (suc n) z) (H.L.At.cancel n z)
        where
        module D = By.Exact 3 (Q.fib→A (3 + n)) (Q.A→B (3 + n)) (Q.B→fib (2 + n))
          (Q.Ker-A→B⊂Im-fib→A (3 + n)) (Q.Im-fib→A⊂Ker-A→B (3 + n))
          (Q.Ker-B→fib⊂Im-A→B (2 + n)) (Q.Im-A→B⊂Ker-B→fib (2 + n))
          (π'-comm (2 + n) {A = T₀})
        z : isContr (fst (Cubical.Homotopy.Group.Base.π'Gr (suc n) H.L.W))
        z = R.vanishing n r e

      divides-top : (n r : ℕ) → r + (4 + n) ≡ 22 → Divides 3 (π'∘∙Hom (3 + n) j)
      divides-top n r e = divides-range n (3 + r) (cong (3 +_) e)

      divides-full : (n r : ℕ) → r + (4 + n) ≡ 21 → Divides 3 (π'∘∙Hom (3 + n) j)
      divides-full n r e = divides-top n (suc r) (cong suc e)

      divides-through : (n r : ℕ) → r + (4 + n) ≡ 19 → Divides 3 (π'∘∙Hom (3 + n) j)
      divides-through n r e = divides-full n (suc (suc r)) (cong suc (cong suc e))

      divides : (n r : ℕ) → r + (4 + n) ≡ 18 → Divides 3 (π'∘∙Hom (3 + n) j)
      divides n r e = divides-through n (suc r) (cong suc e)

      divide-ten : (x : fst (Cubical.Homotopy.Group.Base.π'Gr 9 Q.fib)) →
        T.∥ Σ[ v ∈ fst (Cubical.Homotopy.Group.Base.π'Gr 9 Q.fib) ]
          pos 3 ℤ[ Cubical.Homotopy.Group.Base.π'Gr 9 Q.fib ]· v ≡ x ∥₁
      divide-ten = H.L.At.divide 7 (R.vanishing 6 15 refl)
