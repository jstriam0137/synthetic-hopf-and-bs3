{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhCubicFibre where

-- The two-letter stage detects the fibre of H₃ on ΩS⁷ at the
-- prime three. Its map has a mod-3 acyclic fibre through degree 27.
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
open import StemSeven.JamesStage renaming (module Six to M) using ()
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Truncation as Tr
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import SeventhCubicInvariant using (James; Agreement; pairs)
open import SeventhCubicExtension using (U; V; word; dimension)
import GeneratedRange
open import FibreCohomology using (Acyclic; down; fibre)
open import LoopDetection using (Mod; Killed)
open import MultipleLift using (Divides) renaming (module By to Lift)
import MultipleDetection
import SeventhCubicColumns

Stage = typ M.stage

read : Stage → U
read = fst M.read

abstract
  dim-stage₂ : Dim.Dimension ℓ-zero 12 Stage
  dim-stage₂ = Dim.pushout 11 (λ _ → tt) (fold⋁ ∘ M.J₂.W)
    (Dim.along-equiv (isoToEquiv (invIso (IsoSphereJoin 5 5))) (Dim.sphere 11))
    (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken
      (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken Dim.unit))))))))))))
    (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.sphere 6)))))))

  connected : isConnectedFun 14 read
  connected = isConnectedFunSubtr 14 4 _ M.read-connected

  high : isConnected 19 V
  high = isConnectedPath 19 (sphereConnected 19) _ _

Over : James → Type₀
Over h = (m : Stage) → fst h (read m) ≡ refl

abstract
  section : (h : James) → T.∥ Over h ∥₁
  section h = dim-stage₂ (λ m → fst h (read m) ≡ refl)
    (λ _ → isConnectedSubtr 13 5 (isConnectedPath 18 high _ _))

private
  module Range {X : Pointed₀} (c : isConnected 4 (typ X)) (a : Mod 3 X 27) where
    module D = MultipleDetection.By.On 3 X c
    private
      abstract
        bound : (r s : ℕ) → r + s ≡ 27 → Mod 3 X s
        bound zero s e = subst (Mod 3 X) (sym e) a
        bound (suc r) s e A t = down A s (bound r (suc s)
          (Cubical.Data.Nat.+-suc r s ∙ e) A t)

    abstract
      vanishing : (n r : ℕ) → r + (4 + n) ≡ 27 →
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
      (isConnectedSubtr 6 12 (isConnectedPath 18 high _ _))

    simple : isConnected 3 (typ F.fib)
    simple = connectedFunPresConnected 3 {f = fst}
      (isConnectedSubtr 3 4 (isConnectedPath 7 (sphereConnected 7) _ _)) (isConnectedFunSubtr 3 3 _ projection)

    covers : isConnectedFun 5 i
    covers = isConnectedFunCancel' i fst 5 projection (isConnectedFunSubtr 5 9 _ connected)

    full : (v : typ F.fib) (A : AbGroup ℓ-zero) → Killed 3 (AbGroup→Group A) →
      Acyclic (fiber i v) A 27
    full v A k = T.rec (Cubical.Foundations.Equiv.isPropIsEquiv _)
      (λ { (p , q) → fibre i simple A 27 (isEquiv→isEmbedding
        (GeneratedRange.On.restriction 11 (word p) (fst h) refl i (isConnectedSubtr 14 5 high) connected
          dim-stage₂ dimension A 17 (SeventhCubicColumns.On.extended p q h a A k))) v }) pairs

  module Mark (m : Stage) (b : i m ≡ pt F.fib) where
    T₀ : Pointed₀
    T₀ = Stage , m
    j : T₀ →∙ F.fib
    j = i , b
    module Q = π'LES j
    private
      module R = Range {X = Q.fib} (isConnectedSubtr 4 1 (covers (pt F.fib)))
        (full (pt F.fib))
      module H = R.D

    abstract
      divides-full : (n r : ℕ) → r + (4 + n) ≡ 27 → Divides 3 (π'∘∙Hom (3 + n) j)
      divides-full n r e = D.square (H.L.At.divide (suc n) z) (H.L.At.cancel n z)
        where
        module D = Lift.Exact 3 (Q.fib→A (3 + n)) (Q.A→B (3 + n)) (Q.B→fib (2 + n))
          (Q.Ker-A→B⊂Im-fib→A (3 + n)) (Q.Im-fib→A⊂Ker-A→B (3 + n))
          (Q.Ker-B→fib⊂Im-A→B (2 + n)) (Q.Im-A→B⊂Ker-B→fib (2 + n))
          (π'-comm (2 + n) {A = T₀})
        z : isContr (fst (Cubical.Homotopy.Group.Base.π'Gr (suc n) H.L.W))
        z = R.vanishing n r e

open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Group.Base using (π'Gr)
import Cubical.HITs.SetTruncation as S

module On (h : James) (a : Agreement h) where
  module A = At h a
  Base : Over h → Type₀
  Base s = PathP (λ i → fst h (snd M.read i) ≡ refl) (s (pt M.stage)) (snd h)

  abstract
    marked : T.∥ Σ[ s ∈ Over h ] Base s ∥₁
    marked = T.rec T.squash₁ (λ s → T.map (s ,_)
      (Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedSubtr 1 16
        (isConnectedPathP 17 {A = λ i → fst h (snd M.read i) ≡ refl}
          (isConnectedPath 18 high _ _) (s (pt M.stage)) (snd h)))))) (section h)

  module By (s : Over h) (e : Base s) where
    module F = A.F s
    module J = A.Mark s (pt M.stage) (ΣPathP (snd M.read , e))
    module Q = J.Q
    j : M.stage →∙ F.fib
    j = J.j

    private
      agree : (fst , refl) ∘∙ j ≡ M.read
      agree = ΣPathP (refl , sym (rUnit (snd M.read)))

    abstract
      same : (n : ℕ) (x : fst (π'Gr n M.stage)) →
        fst (F.fib→A n) (fst (Q.A→B n) x) ≡ fst (π'∘∙Hom n M.read) x
      same n = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂
        (sym (∘∙-assoc (fst , refl) j u) ∙ cong (_∘∙ u) agree)
