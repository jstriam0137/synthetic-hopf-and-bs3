{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarFiniteComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
import HopfInvariantOne.Algebra.ColoredCobarFiniteCone as Cone
import HopfInvariantOne.Algebra.ColoredCobarBoundedSquare as Bounded
import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology as Coh
import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex as Blocks

module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m : ℕ) where
  open AbGroupStr (V .snd) using (0g; _+_; +Assoc; +IdL; +IdR)
  module K = Cone.At A combine V twice m
  module Q = K.R
  module F = K.F
  module C = Coh.At V twice
  module B = Blocks.At V twice

  Colored Normal : ℕ → ℕ → Type₀
  Colored j zero = Unit
  Colored j (suc n) = Q.W m j × Colored (suc j) n
  Normal j zero = Unit
  Normal j (suc n) = Q.N j × Normal (suc j) n

  cz : ∀ j n → Colored j n
  cz j zero = tt
  cz j (suc n) = (λ _ _ → 0g) , cz (suc j) n
  nz : ∀ j n → Normal j n
  nz j zero = tt
  nz j (suc n) = (λ _ → 0g) , nz (suc j) n

  addC : ∀ j n → Colored j n → Colored j n → Colored j n
  addC j zero tt tt = tt
  addC j (suc n) (f , fs) (g , gs) = (λ t x → f t x + g t x) , addC (suc j) n fs gs

  include : ∀ j n → Normal j n → Colored j n
  include j zero tt = tt
  include j (suc n) (v , vs) = (λ t → C.constant (v t)) , include (suc j) n vs

  dC : ∀ j n → Q.W m j → Colored j n → Colored j n
  dC j zero u tt = tt
  dC j (suc n) u (f , fs) = (λ t x → u t x + B.δ (f t) x) , dC (suc j) n (Q.c-step f) fs
  dN : ∀ j n → Q.N j → Normal j n → Normal j n
  dN j zero u tt = tt
  dN j (suc n) u (v , vs) = u , dN (suc j) n (Q.n-step v) vs

  pair : ∀ j n → Colored j n → Normal j n → F.Row j n
  pair j zero tt tt = tt
  pair j (suc n) (f , fs) (v , vs) = (λ t → f t , v t) , pair (suc j) n fs vs

  col : ∀ j n → F.Row j n → Colored j n
  col j zero tt = tt
  col j (suc n) (z , zs) = (λ t → z t .fst) , col (suc j) n zs
  norm : ∀ j n → F.Row j n → Normal j n
  norm j zero tt = tt
  norm j (suc n) (z , zs) = (λ t → z t .snd) , norm (suc j) n zs

  col-pair : ∀ j n c v → col j n (pair j n c v) ≡ c
  col-pair j zero tt tt = refl
  col-pair j (suc n) (f , fs) (v , vs) = cong (f ,_) (col-pair (suc j) n fs vs)
  norm-pair : ∀ j n c v → norm j n (pair j n c v) ≡ v
  norm-pair j zero tt tt = refl
  norm-pair j (suc n) (f , fs) (v , vs) = cong (v ,_) (norm-pair (suc j) n fs vs)
  pair-components : ∀ j n z → pair j n (col j n z) (norm j n z) ≡ z
  pair-components j zero tt = refl
  pair-components j (suc n) (z , zs) = cong (z ,_) (pair-components (suc j) n zs)
  zeros-pair : ∀ j n → pair j n (cz j n) (nz j n) ≡ F.zeros j n
  zeros-pair j zero = refl
  zeros-pair j (suc n) = cong (F.Gp.0g j ,_) (zeros-pair (suc j) n)
  compute : ∀ j n u v c z
    → F.total j n (λ t → u t , v t) (pair j n c z)
    ≡ pair j n (addC j n (dC j n u c) (include j n z)) (dN j n v z)
  compute j zero u v tt tt = refl
  compute j (suc n) u v (f , fs) (a , as) = ΣPathP (funExt (λ t → ΣPathP
    (funExt (λ x → +Assoc (u t x) (B.δ (f t) x) (C.constant (a t) x)) , +IdR (v t)))
    , compute (suc j) n (Q.c-step f) (Q.n-step a) fs as)

  n-zero : ∀ j n → dN j n (λ _ → 0g) (nz j n) ≡ nz j n
  n-zero j zero = refl
  n-zero j (suc n) = ΣPathP (refl , cong (λ v → dN (suc j) n v (nz (suc j) n))
    (funExt (λ t → cong snd (funExt⁻ (IsGroupHom.pres1 (Q.coupling m j .snd)) t))) ∙ n-zero (suc j) n)
  c-zero : ∀ {n k} (x : Cell n k) → C.constant 0g x ≡ 0g
  c-zero no-colors = refl
  c-zero (skip x) = c-zero x
  c-zero (end x) = c-zero x
  c-zero (more x) = refl
  include-zero : ∀ j n → include j n (nz j n) ≡ cz j n
  include-zero j zero = refl
  include-zero j (suc n) = ΣPathP (funExt (λ t → funExt c-zero) , include-zero (suc j) n)
  zero-plus : ∀ j n → addC j n (cz j n) (cz j n) ≡ cz j n
  zero-plus j zero = refl
  zero-plus j (suc n) = ΣPathP (funExt (λ t → funExt (λ x → +IdL 0g)) , zero-plus (suc j) n)
  twice-C : ∀ j n c → addC j n c c ≡ cz j n
  twice-C j zero tt = refl
  twice-C j (suc n) (f , fs) = ΣPathP (funExt (λ t → funExt (λ x → twice (f t x))) , twice-C (suc j) n fs)

  module UsingPrimitive
    (solve-cone : (z : F.Row zero m) → F.total zero m (F.Gp.0g zero) z ≡ F.zeros zero m
      → Σ[ y ∈ F.Row zero m ] F.total zero m (F.Gp.0g zero) y ≡ z) where
    δ = dC zero m (λ _ _ → 0g)
    ∂ = dN zero m (λ _ → 0g)
    i = include zero m
    private
      lift-cycle : ∀ c v → addC zero m (δ c) (i v) ≡ cz zero m → ∂ v ≡ nz zero m
        → Σ[ h ∈ Colored zero m ] Σ[ a ∈ Normal zero m ]
           (addC zero m (δ h) (i a) ≡ c) × (∂ a ≡ v)
      lift-cycle c v eq₁ eq₂ = h , a , ceq , neq
        where
        sol = solve-cone (pair zero m c v)
          (compute zero m (λ _ _ → 0g) (λ _ → 0g) c v ∙ cong₂ (pair zero m) eq₁ eq₂ ∙ zeros-pair zero m)
        h = col zero m (sol .fst)
        a = norm zero m (sol .fst)
        pair-eq : pair zero m (addC zero m (δ h) (i a)) (∂ a) ≡ pair zero m c v
        pair-eq = sym (compute zero m (λ _ _ → 0g) (λ _ → 0g) h a)
          ∙ cong (F.total zero m (F.Gp.0g zero)) (pair-components zero m (sol .fst)) ∙ sol .snd
        ceq = sym (col-pair zero m (addC zero m (δ h) (i a)) (∂ a)) ∙ cong (col zero m) pair-eq ∙ col-pair zero m c v
        neq = sym (norm-pair zero m (addC zero m (δ h) (i a)) (∂ a)) ∙ cong (norm zero m) pair-eq ∙ norm-pair zero m c v

    -- Every colored cocycle has the actual same-tensor representative
    -- modulo a boundary. If that inclusion is a boundary, the
    -- normalized cocycle already has a normalized primitive.
    surjective-cycle : ∀ c → δ c ≡ cz zero m
      → Σ[ v ∈ Normal zero m ] (∂ v ≡ nz zero m) ×
         (Σ[ h ∈ Colored zero m ] addC zero m (δ h) (i v) ≡ c)
    surjective-cycle c closed = ys .snd .fst , ys .snd .snd .snd , ys .fst , ys .snd .snd .fst
      where
      ys = lift-cycle c (nz zero m) (cong₂ (addC zero m) closed (include-zero zero m) ∙ zero-plus zero m) (n-zero zero m)
    reflects-boundary : ∀ v → ∂ v ≡ nz zero m → ∀ h → δ h ≡ i v → Σ[ a ∈ Normal zero m ] ∂ a ≡ v
    reflects-boundary v closed h eq = ys .snd .fst , ys .snd .snd .snd
      where
      ys = lift-cycle h v (cong (λ x → addC zero m x (i v)) eq ∙ twice-C zero m (i v)) closed


  module FromSquare (square : K.Slices.SlicesSquareZero) where
    module Exact = K.FromSquare square
    open UsingPrimitive Exact.acyclic public
  module Finite = Bounded.At A combine V twice m
  module FromFiniteSquare (square : Finite.FiniteSquare) where
    open UsingPrimitive (Finite.acyclic square) public
