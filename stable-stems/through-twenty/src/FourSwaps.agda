{-# OPTIONS --safe --cubical --guardedness #-}
module FourSwaps where

-- Four simultaneous transpositions have a coherent contraction.
-- We work in pointed maps so the two-dimensional witness can be
-- lifted through any number of preceding pairs of loop coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
import CancelTurns as D
import DoubleTranspose
open D using (_⊕_)

private
  ∂ : I → I
  ∂ i = i ∨ ~ i

module Block (X : Pointed₀) where
  Y = (Ω^ 8) X
  V = typ Y
  e = pt Y

  swap : V → V
  swap z a b c d i j k l = z b a d c j i l k

  private
    Z = Y →∙ Y

    -- The two halves are conjugate by exchanging the two blocks.
    last first exchange : V → V
    last z a b c d i j k l = z a b c d j i l k
    first z a b c d i j k l = z b a d c i j k l
    exchange z a b c d i j k l = z i j k l a b c d

    A B S : Z → Z
    A f = (λ x → last (fst f x)) , cong last (snd f)
    B f = (λ x → first (fst f x)) , cong first (snd f)
    S f = (λ x → exchange (fst f x)) , cong exchange (snd f)

    module H = DoubleTranspose.At X

    h : (z : Z) → A z ≡ z
    h z t = (λ x a b c d → H.relative (∂ a ∨ ∂ b ∨ ∂ c ∨ ∂ d)
      (inS (fst z x a b c d)) t) ,
      λ s a b c d → H.relative (s ∨ ∂ a ∨ ∂ b ∨ ∂ c ∨ ∂ d)
        (inS (snd z s a b c d)) t

    slide : S ≡ idfun Z
    slide = funExt λ z → scroll₁ z ⊕ scroll₂ z
      where
      middle p q r s : V → V
      middle z a b c d i j k l = z a b k l i j c d
      p z a b c d i j k l = z i k a b j l c d
      q z a b c d i j k l = z a b i k c d j l
      r z a b c d i j k l = z c d k l a i b j
      s z a b c d i j k l = z a b i j c k d l

      M P Q R W : Z → Z
      M f = (λ x → middle (fst f x)) , cong middle (snd f)
      P f = (λ x → p (fst f x)) , cong p (snd f)
      Q f = (λ x → q (fst f x)) , cong q (snd f)
      R f = (λ x → r (fst f x)) , cong r (snd f)
      W f = (λ x → s (fst f x)) , cong s (snd f)

      scroll₁ : (z : Z) → S z ≡ M z
      scroll₁ z = cong R (h (P (M z)))

      scroll₂ : (z : Z) → M z ≡ z
      scroll₂ z = cong W (h (Q z))

    k : (z : Z) → B z ≡ z
    k z = cong S (h (S z))

    same : (z : Z) → h (A z) ⊕ h z ≡ k (B z) ⊕ k z
    same z = D.compare S slide A h (λ y → h (A y)) (S z)

    face : (z : Z) → Square (h (B z)) (h z) (k (A z)) (k z)
    face z i = h (k z i)

    regular : (z : Z) →
      (h (A z) ⊕ sym (k (A z))) ⊕ (h (B z) ⊕ sym (k (B z))) ≡ refl
    regular z = D.cancel {r = h (A z)} {s = k (B z)} {p = h z} {q = k z}
      {l = k (A z)} {m = h (B z)} (face z) (same z)

    unit : Z
    unit = idfun V , refl

  pre : (Y →∙ Y) → Y →∙ Y
  pre f = (λ x → fst f (swap x)) , snd f

  abstract
    path : Path (Y →∙ Y) (swap , refl) (idfun V , refl)
    path = h (B unit) ⊕ sym (k (B unit))

    square : Square (cong pre path) refl refl path
    square = compPath→Square (sym (lUnit refl)
      ∙ sym (cong (_⊕ path) (D.distribute pre (h (B unit)) (sym (k (B unit)))) ∙ regular unit)
      ∙ D.expose (cong pre path) path)

  -- Straighten the basepoint track on a prescribed union of faces.
  -- Using the same filler on the two variable sides of the square
  -- makes their restrictions agree with the path by computation.
  relative : (φ : I) (z : V [ φ ↦ (λ _ → e) ]) → I → I → V
  relative φ z t = hfill (λ u → λ
    { (φ = i1) → snd (path t) u
    ; (t = i0) → swap (outS z)
    ; (t = i1) → outS z }) (inS (fst (path t) (outS z)))

  relative-square : (φ : I) (z : V [ φ ↦ (λ _ → e) ]) → I → I → V
  relative-square φ z i j = hcomp (λ u → λ
    { (φ = i1) → snd (square i j) u
    ; (i = i0) → relative φ (inS (swap (outS z))) j u
    ; (i = i1) → outS z
    ; (j = i0) → outS z
    ; (j = i1) → relative φ z i u }) (fst (square i j) (outS z))

-- An operation on based cubes acts also on cubes with prescribed
-- constant faces. Keep the faces in the type when adjoining a pair.
module Faces (Y : Pointed₀) where
  private
    V = typ Y
    e = pt Y

  cube = λ (φ : I) → V [ φ ↦ (λ _ → e) ]
  action = (φ : I) → cube φ → cube φ

  twice = λ (f : action) (φ : I) (z : cube φ) → f φ (inS (outS (f φ z)))

  line = λ (f g : action) → (φ : I) (z : cube φ) (i : I) →
    V [ φ ∨ ∂ i ↦ (λ { (φ = i1) → e
                     ; (i = i0) → outS (f φ z)
                     ; (i = i1) → outS (g φ z) }) ]

  coherence = λ (f g : action) (h : line f g) (d : line (twice f) (twice g)) →
    (φ : I) (z : cube φ) (i j : I) →
    V [ φ ∨ ∂ i ∨ ∂ j ↦ (λ
      { (φ = i1) → e
      ; (i = i0) → outS (h φ (inS (outS (f φ z))) j)
      ; (i = i1) → outS (d φ z j)
      ; (j = i0) → outS (twice f φ z)
      ; (j = i1) → outS (g φ (inS (outS (h φ z i)))) }) ]

-- Adjoining a transposition preserves a comparison of actions and
-- its coherence. The extra coordinates occur twice on the square,
-- so only the action and the first path reverse them.
module Extend (Y : Pointed₀) where
  private
    module L = Faces Y
    module N = Faces (Ω (Ω Y))

  action : L.action → N.action
  action f φ z = inS λ i j → outS (f (φ ∨ ∂ i ∨ ∂ j) (inS (outS z j i)))

  step : {f g : L.action} → L.line f g → N.line (action f) (action g)
  step h φ z t = inS λ i j → outS (h (φ ∨ ∂ i ∨ ∂ j) (inS (outS z j i)) t)

  double : {f g : L.action} → L.line (L.twice f) (L.twice g) →
    N.line (N.twice (action f)) (N.twice (action g))
  double d φ z t = inS λ i j → outS (d (φ ∨ ∂ i ∨ ∂ j) (inS (outS z i j)) t)

  square : {f g : L.action} {h : L.line f g} {d : L.line (L.twice f) (L.twice g)} →
    L.coherence f g h d → N.coherence (action f) (action g)
      (step {f} {g} h) (double {f} {g} d)
  square q φ z u v = inS λ i j → outS (q (φ ∨ ∂ i ∨ ∂ j) (inS (outS z i j)) u v)

-- Comparing the two norms uses a square. At any concrete prefix
-- length, both twice-iterated swaps are the identity by reduction.
module Compare (Y : Pointed₀) (f g : Faces.action Y) (h : Faces.line Y f g)
  (d : Faces.line Y (Faces.twice Y f) (Faces.twice Y g))
  (q : Faces.coherence Y f g h d) where
  private V = typ Y

  T U : V → V
  T z = outS (f i0 (inS z))
  U z = outS (g i0 (inS z))

  join : (z : V) → T z ≡ U z
  join z t = outS (h i0 (inS z) t)

  twice : (z : V) → T (T z) ≡ U (U z)
  twice z t = outS (d i0 (inS z) t)

  private
    coherent : (z : V) → Square (join (T z)) (twice z) refl (cong U (join z))
    coherent z i j = outS (q i0 (inS z) i j)

  abstract
    ascend : (z : V) (p : U z ≡ z) →
      Square (cong T (join z ⊕ p) ⊕ (join z ⊕ p)) (cong U p ⊕ p) (twice z) refl
    ascend z p = D.change {r = join (T z)} {s = cong U (join z)}
      (join z) p (cong T (join z ⊕ p)) (cong U p) (D.adjust T U join z p) (coherent z)

    descend : (z : V) (p : T z ≡ z) →
      Square (cong T p ⊕ p) (cong U (sym (join z) ⊕ p) ⊕ (sym (join z) ⊕ p)) (twice z) refl
    descend z p = subst (λ u → Square (cong T u ⊕ u)
      (cong U (sym (join z) ⊕ p) ⊕ (sym (join z) ⊕ p)) (twice z) refl)
      (D.unwind (join z) p) (ascend z (sym (join z) ⊕ p))

module Four (X : Pointed₀) where
  private module B = Block X
  Z = B.Y
  private module N = Faces Z

  full short : N.action
  full φ z = inS (B.swap (outS z))
  short φ z = z

  step : N.line full short
  step φ z i = inS (B.relative φ z i i1)

  double : N.line (N.twice full) (N.twice short)
  double φ z i = inS (outS z)

  square : N.coherence full short step double
  square φ z i j = inS (B.relative-square φ z i j)

-- The same construction for a whole block. Taking four pairs at
-- once bounds the number of nested substitutions in the face terms.
private
  boundary : I → I → I → I → I → I → I → I → I → I
  boundary φ a b c e i j k l = φ ∨ ∂ a ∨ ∂ b ∨ ∂ c ∨ ∂ e ∨ ∂ i ∨ ∂ j ∨ ∂ k ∨ ∂ l

module ExtendBlock (Y : Pointed₀) where
  private
    module L = Faces Y
    module N = Faces ((Ω^ 8) Y)

  action : L.action → N.action
  action f φ z = inS λ a b c e i j k l →
    outS (f (boundary φ a b c e i j k l) (inS (outS z b a e c j i l k)))

  step : {f g : L.action} → L.line f g → N.line (action f) (action g)
  step h φ z t = inS λ a b c e i j k l →
    outS (h (boundary φ a b c e i j k l) (inS (outS z b a e c j i l k)) t)

  double : {f g : L.action} → L.line (L.twice f) (L.twice g) →
    N.line (N.twice (action f)) (N.twice (action g))
  double d φ z t = inS λ a b c e i j k l →
    outS (d (boundary φ a b c e i j k l) (inS (outS z a b c e i j k l)) t)

  square : {f g : L.action} {h : L.line f g} {d : L.line (L.twice f) (L.twice g)} →
    L.coherence f g h d → N.coherence (action f) (action g)
      (step {f} {g} h) (double {f} {g} d)
  square q φ z u v = inS λ a b c e i j k l →
    outS (q (boundary φ a b c e i j k l) (inS (outS z a b c e i j k l)) u v)

-- Pₙ compares n consecutive swaps with the first n − 4.
module Cases (X : Pointed₀) where
  private
    module P₄ = Four X

    module P₅ where
      open P₄ renaming (full to f; short to g; step to h; double to d; square to q; Z to Y)
      Z = Ω (Ω Y)
      full = Extend.action Y f
      short = Extend.action Y g
      step = Extend.step Y {f} {g} h
      double = Extend.double Y {f} {g} d
      square = Extend.square Y {f} {g} {h} {d} q

    module P₆ where
      open P₅ renaming (full to f; short to g; step to h; double to d; square to q; Z to Y)
      Z = Ω (Ω Y)
      full = Extend.action Y f
      short = Extend.action Y g
      step = Extend.step Y {f} {g} h
      double = Extend.double Y {f} {g} d
      square = Extend.square Y {f} {g} {h} {d} q

    module P₉ where
      open P₅ renaming (full to f; short to g; step to h; double to d; square to q; Z to Y)
      Z = (Ω^ 8) Y
      full = ExtendBlock.action Y f
      short = ExtendBlock.action Y g
      step = ExtendBlock.step Y {f} {g} h
      double = ExtendBlock.double Y {f} {g} d
      square = ExtendBlock.square Y {f} {g} {h} {d} q

    module P₁₀ where
      open P₆ renaming (full to f; short to g; step to h; double to d; square to q; Z to Y)
      Z = (Ω^ 8) Y
      full = ExtendBlock.action Y f
      short = ExtendBlock.action Y g
      step = ExtendBlock.step Y {f} {g} h
      double = ExtendBlock.double Y {f} {g} d
      square = ExtendBlock.square Y {f} {g} {h} {d} q

    module P₁₃ where
      open P₉ renaming (full to f; short to g; step to h; double to d; square to q; Z to Y)
      Z = (Ω^ 8) Y
      full = ExtendBlock.action Y f
      short = ExtendBlock.action Y g
      step = ExtendBlock.step Y {f} {g} h
      double = ExtendBlock.double Y {f} {g} d
      square = ExtendBlock.square Y {f} {g} {h} {d} q

    module P₁₄ where
      open P₁₀ renaming (full to f; short to g; step to h; double to d; square to q; Z to Y)
      Z = (Ω^ 8) Y
      full = ExtendBlock.action Y f
      short = ExtendBlock.action Y g
      step = ExtendBlock.step Y {f} {g} h
      double = ExtendBlock.double Y {f} {g} d
      square = ExtendBlock.square Y {f} {g} {h} {d} q

    module P₁₇ where
      open P₁₃ renaming (full to f; short to g; step to h; double to d; square to q; Z to Y)
      Z = (Ω^ 8) Y
      full = ExtendBlock.action Y f
      short = ExtendBlock.action Y g
      step = ExtendBlock.step Y {f} {g} h
      double = ExtendBlock.double Y {f} {g} d
      square = ExtendBlock.square Y {f} {g} {h} {d} q

    module P₁₈ where
      open P₁₄ renaming (full to f; short to g; step to h; double to d; square to q; Z to Y)
      Z = (Ω^ 8) Y
      full = ExtendBlock.action Y f
      short = ExtendBlock.action Y g
      step = ExtendBlock.step Y {f} {g} h
      double = ExtendBlock.double Y {f} {g} d
      square = ExtendBlock.square Y {f} {g} {h} {d} q

  module Swap₅ = Compare P₅.Z P₅.full P₅.short P₅.step P₅.double P₅.square
  module Swap₆ = Compare P₆.Z P₆.full P₆.short P₆.step P₆.double P₆.square
  module Swap₉ = Compare P₉.Z P₉.full P₉.short P₉.step P₉.double P₉.square
  module Swap₁₀ = Compare P₁₀.Z P₁₀.full P₁₀.short P₁₀.step P₁₀.double P₁₀.square
  module Swap₁₃ = Compare P₁₃.Z P₁₃.full P₁₃.short P₁₃.step P₁₃.double P₁₃.square
  module Swap₁₄ = Compare P₁₄.Z P₁₄.full P₁₄.short P₁₄.step P₁₄.double P₁₄.square
  module Swap₁₇ = Compare P₁₇.Z P₁₇.full P₁₇.short P₁₇.step P₁₇.double P₁₇.square
  module Swap₁₈ = Compare P₁₈.Z P₁₈.full P₁₈.short P₁₈.step P₁₈.double P₁₈.square
