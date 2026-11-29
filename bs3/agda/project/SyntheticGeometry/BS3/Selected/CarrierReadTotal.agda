{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.CarrierReadTotal where

-- Embed the complete two-free-edge carrier reading in the fixed-vertex
-- four-edge frame used by the normalizer image calculus.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.CarrierReadComposition as C
import SyntheticGeometry.BS3.Selected.TotalSquareReadComposition as T
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as I
import SyntheticGeometry.BS3.Selected.DependentReadComposition as Read
import SyntheticGeometry.BS3.Selected.DependentReadReindexing as Reindex
open import Cubical.Foundations.Path using (Square→compPath)
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R

private variable ℓX ℓY ℓZ : Level

embed : {X : Type ℓX} {n s : X} {p q : n ≡ s}
  → C.Frame p q → T.Total n s
embed {p = p} {q} d .fst = I.quad p q (d .fst) (sym (d .snd .fst))
embed d .snd = d .snd .snd

eta : {X : Type ℓX} {n s : X} → T.Total n s → T.Total n s
eta d .fst = I.quad (d .fst I.top) (d .fst I.bottom)
  (d .fst I.outgoing) (d .fst I.incoming)
eta d .snd = d .snd

eta-path : {X : Type ℓX} {n s : X} (d : T.Total n s) → d ≡ eta d
eta-path d t .fst I.top = d .fst I.top
eta-path d t .fst I.bottom = d .fst I.bottom
eta-path d t .fst I.outgoing = d .fst I.outgoing
eta-path d t .fst I.incoming = d .fst I.incoming
eta-path d t .snd = d .snd

eta-idempotent : {X : Type ℓX} {n s : X} (d : T.Total n s)
  → eta-path (eta d) ≡ refl {x = eta d}
eta-idempotent d h t .fst I.top = d .fst I.top
eta-idempotent d h t .fst I.bottom = d .fst I.bottom
eta-idempotent d h t .fst I.outgoing = d .fst I.outgoing
eta-idempotent d h t .fst I.incoming = d .fst I.incoming
eta-idempotent d h t .snd = d .snd

map-beta : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {n s : X} {p q : n ≡ s} (d : C.Frame p q)
  → T.post f (embed d) ≡ embed (C.post f d)
map-beta f d = eta-path (T.post f (embed d))

map-composition : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X} {p q : n ≡ s} (d : C.Frame p q)
  → map-beta (g ∘ f) d
    ≡ cong (T.post g) (map-beta f d) ∙ map-beta g (C.post f d)
map-composition f g d = rUnit (map-beta (g ∘ f) d)
  ∙ sym (Square→compPath (λ t u → eta-path (T.post g (map-beta f d t)) u))

-- Written by edge clauses, this has exactly the original four component
-- gauges and raw cell reader, before the finite-frame eta normalization.
actual : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X} {p q : n ≡ s}
  {x : C.Frame p q} {y : C.Frame (cong f p) (cong f q)}
  → C.post f x ≡ y → T.post f (embed x) ≡ embed y
actual f {p = p} h t .fst I.top = cong f p
actual f {q = q} h t .fst I.bottom = cong f q
actual f h t .fst I.outgoing = h t .fst
actual f h t .fst I.incoming = sym (h t .snd .fst)
actual f h t .snd = h t .snd .snd

actual-normalization : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {n s : X} {p q : n ≡ s} {x : C.Frame p q}
  {y : C.Frame (cong f p) (cong f q)} (h : C.post f x ≡ y)
  → actual f h ≡ map-beta f x ∙ cong embed h
actual-normalization f {y = y} h = rUnit (actual f h)
  ∙ cong (actual f h ∙_) (sym (eta-idempotent (embed y)))
  ∙ Square→compPath (λ t u → eta-path (actual f h t) u)

actual-reader : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {n s : X} {p q : n ≡ s} {x : C.Frame p q}
  {y : C.Frame (cong f p) (cong f q)} (h : C.post f x ≡ y)
  → Read.read I.Fill (actual f h) ≡ fromPathP (λ t → h t .snd .snd)
actual-reader f h = refl

private
  regroup : ∀ {ℓ} {A : Type ℓ} {a₀ a₁ a₂ a₃ a₄ a₅ : A}
    (a : a₀ ≡ a₁) (b : a₁ ≡ a₂) (c : a₂ ≡ a₃) (d : a₃ ≡ a₄)
    (e : a₁ ≡ a₅) (f : a₅ ≡ a₃)
    → e ∙ f ≡ b ∙ c → (a ∙ b) ∙ (c ∙ d) ≡ (a ∙ e) ∙ (f ∙ d)
  regroup a b c d e f h = sym (assoc a b (c ∙ d))
    ∙ cong (a ∙_) (assoc b c d)
    ∙ cong (λ p → a ∙ p ∙ d) (sym h)
    ∙ cong (a ∙_) (sym (assoc e f d))
    ∙ assoc a e (f ∙ d)

module Composition {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X} {p q : n ≡ s}
  (x : C.Frame p q)
  (y : C.Frame (cong f p) (cong f q))
  (z : C.Frame (cong (g ∘ f) p) (cong (g ∘ f) q))
  (h : C.post f x ≡ y) (k : C.post g y ≡ z)
  (direct : C.post (g ∘ f) x ≡ z)
  (H : direct ≡ cong (C.post g) h ∙ k) where

  first : T.post f (embed x) ≡ embed y
  first = map-beta f x ∙ cong embed h
  second : T.post g (embed y) ≡ embed z
  second = map-beta g y ∙ cong embed k
  composite : T.post (g ∘ f) (embed x) ≡ embed z
  composite = map-beta (g ∘ f) x ∙ cong embed direct
  pasted : T.post (g ∘ f) (embed x) ≡ embed z
  pasted = cong (T.post g) first ∙ second

  private
    naturality : cong (T.post g) (cong embed h) ∙ map-beta g y
      ≡ map-beta g (C.post f x) ∙ cong embed (cong (C.post g) h)
    naturality = Square→compPath (λ t u → map-beta g (h t) u)

  complete : composite ≡ pasted
  complete = cong₂ _∙_ (map-composition f g x)
      (cong (cong embed) H ∙ congFunct embed (cong (C.post g) h) k)
    ∙ regroup (cong (T.post g) (map-beta f x)) (map-beta g (C.post f x))
      (cong embed (cong (C.post g) h)) (cong embed k)
      (cong (T.post g) (cong embed h)) (map-beta g y) naturality
    ∙ cong (_∙ second) (sym (congFunct (T.post g) (map-beta f x) (cong embed h)))

  module Reader = T.Diagram f g
    (embed x .fst) (embed x .snd) (embed y .fst) (embed y .snd)
    (embed z .fst) (embed z .snd) first second

  projection : cong fst composite ≡ I.chain f g Reader.i Reader.j
  projection = cong (cong fst) complete ∙ Reader.projection

  adjust : I.map (g ∘ f) (embed x .fst) ≡ embed z .fst → I.Fill (embed z .fst)
  adjust r = I.change r (R.map-square (g ∘ f) (embed x .snd))

  readback : Read.read I.Fill composite ≡ cong adjust projection ∙ Reader.γ
  readback = Reindex.Variation.change I.Fill composite complete
    ∙ cong (cong adjust (cong (cong fst) complete) ∙_) Reader.readback
    ∙ assoc (cong adjust (cong (cong fst) complete))
      (cong adjust Reader.projection) Reader.γ
    ∙ cong (_∙ Reader.γ)
      (sym (congFunct adjust (cong (cong fst) complete) Reader.projection))

  private
    Packed : Type ℓZ
    Packed = Σ[ top ∈ g (f n) ≡ g (f s) ] Σ[ bottom ∈ g (f n) ≡ g (f s) ] C.Frame top bottom
    pack : T.Total (g (f n)) (g (f s)) → Packed
    pack d = d .fst I.top , d .fst I.bottom , d .fst I.outgoing , sym (d .fst I.incoming) , d .snd
    include : C.Frame (cong (g ∘ f) p) (cong (g ∘ f) q) → Packed
    include d = cong (g ∘ f) p , cong (g ∘ f) q , d
    packed-comparison : cong include direct
      ≡ cong pack (cong (T.post g) (actual f h) ∙ actual g k)
    packed-comparison = cong (cong include) H
      ∙ congFunct include (cong (C.post g) h) k
      ∙ sym (congFunct pack (cong (T.post g) (actual f h)) (actual g k))

  actual-complete : actual (g ∘ f) direct
    ≡ cong (T.post g) (actual f h) ∙ actual g k
  actual-complete a t .fst I.top = packed-comparison a t .fst
  actual-complete a t .fst I.bottom = packed-comparison a t .snd .fst
  actual-complete a t .fst I.outgoing = packed-comparison a t .snd .snd .fst
  actual-complete a t .fst I.incoming = sym (packed-comparison a t .snd .snd .snd .fst)
  actual-complete a t .snd = packed-comparison a t .snd .snd .snd .snd

  module ActualReader = T.Diagram f g
    (embed x .fst) (embed x .snd) (embed y .fst) (embed y .snd)
    (embed z .fst) (embed z .snd) (actual f h) (actual g k)

  actual-projection : cong fst (actual (g ∘ f) direct)
    ≡ I.chain f g ActualReader.i ActualReader.j
  actual-projection = cong (cong fst) actual-complete ∙ ActualReader.projection

  actual-readback : Read.read I.Fill (actual (g ∘ f) direct)
    ≡ cong adjust actual-projection ∙ ActualReader.γ
  actual-readback = Reindex.Variation.change I.Fill (actual (g ∘ f) direct) actual-complete
    ∙ cong (cong adjust (cong (cong fst) actual-complete) ∙_) ActualReader.readback
    ∙ assoc (cong adjust (cong (cong fst) actual-complete))
      (cong adjust ActualReader.projection) ActualReader.γ
    ∙ cong (_∙ ActualReader.γ)
      (sym (congFunct adjust (cong (cong fst) actual-complete) ActualReader.projection))

