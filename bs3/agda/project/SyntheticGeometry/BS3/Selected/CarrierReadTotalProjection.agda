{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierReadTotalProjection where

-- Exact component laws for the retained full frame-reading comparison.
-- This candidate must be accepted before concrete H actions may use it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.CarrierReadComposition as C
import SyntheticGeometry.BS3.Selected.CarrierReadTotal as R
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as S
import SyntheticGeometry.BS3.Selected.TotalSquareReadComposition
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as Functor
import SyntheticGeometry.BS3.Selected.MarkedInverseCoherence as CompositionLaw

private variable ℓX ℓY ℓZ : Level

module Composition {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X} {p q : n ≡ s}
  (x : C.Frame p q)
  (y : C.Frame (cong f p) (cong f q))
  (z : C.Frame (cong (g ∘ f) p) (cong (g ∘ f) q))
  (h : C.post f x ≡ y) (k : C.post g y ≡ z)
  (direct : C.post (g ∘ f) x ≡ z)
  (H : direct ≡ cong (C.post g) h ∙ k) where
  private
    first = cong (C.post g) h
    last = k
    total-first = cong (SyntheticGeometry.BS3.Selected.TotalSquareReadComposition.post g) (R.actual f h)
    total-last = R.actual g k

  private
    Structured : Type ℓZ
    Structured = Σ[ top ∈ g (f n) ≡ g (f s) ] Σ[ bottom ∈ g (f n) ≡ g (f s) ] C.Frame top bottom
    pack : SyntheticGeometry.BS3.Selected.TotalSquareReadComposition.Total (g (f n)) (g (f s)) → Structured
    pack d = d .fst S.top , d .fst S.bottom , d .fst S.outgoing , sym (d .fst S.incoming) , d .snd
    include : C.Frame (cong (g ∘ f) p) (cong (g ∘ f) q) → Structured
    include d = cong (g ∘ f) p , cong (g ∘ f) q , d

  cube : cong include direct ≡ cong pack (total-first ∙ total-last)
  cube = cong (cong include) H
    ∙ congFunct include first last
    ∙ sym (congFunct pack total-first total-last)

  complete : R.actual (g ∘ f) direct ≡ total-first ∙ total-last
  complete a t .fst S.top = cube a t .fst
  complete a t .fst S.bottom = cube a t .snd .fst
  complete a t .fst S.outgoing = cube a t .snd .snd .fst
  complete a t .fst S.incoming = sym (cube a t .snd .snd .snd .fst)
  complete a t .snd = cube a t .snd .snd .snd .snd

  normalize : ∀ {ℓW} {W : Type ℓW} (evaluate : Structured → W)
    → cong (cong evaluate) cube ∙ congFunct (evaluate ∘ pack) total-first total-last
      ≡ cong (cong (evaluate ∘ include)) H ∙ congFunct (evaluate ∘ include) first last
  normalize evaluate =
    cong (_∙ combined)
      (congFunct (cong evaluate) head (middle ∙ sym tail)
        ∙ cong (a ∙_) (congFunct (cong evaluate) middle (sym tail)))
    ∙ cong ((a ∙ (b ∙ sym c)) ∙_) (Functor.composition pack evaluate total-first total-last)
    ∙ sym (assoc a (b ∙ sym c) (c ∙ d))
    ∙ cong (a ∙_) (sym (assoc b (sym c) (c ∙ d))
      ∙ cong (b ∙_) (compPathl-cancel (sym c) d))
    ∙ cong (a ∙_) (sym (Functor.composition include evaluate first last))
    where
    head = cong (cong include) H
    middle = congFunct include first last
    tail = congFunct pack total-first total-last
    a = cong (cong evaluate) head
    b = cong (cong evaluate) middle
    c = cong (cong evaluate) tail
    d = congFunct evaluate (cong pack total-first) (cong pack total-last)
    combined = congFunct (evaluate ∘ pack) total-first total-last

  private
    module Actual = R.Composition f g x y z h k direct H
      using (actual-complete; actual-projection)
    module Reader = R.Composition.ActualReader f g x y z h k direct H using (i; j)

    right-solve : ∀ {ℓ} {A : Type ℓ} {u v w : A}
      (a : u ≡ v) (c : v ≡ w) (d : u ≡ w)
      → a ∙ c ≡ d → a ≡ d ∙ sym c
    right-solve a c d proof = sym (compPathr-cancel (sym c) a)
      ∙ cong (_∙ sym c) proof

    component : ∀ {ℓW} {W : Type ℓW}
      (evaluate : S.Frame (g (f n)) (g (f s)) → W)
      → cong (cong evaluate) Actual.actual-projection
          ∙ congFunct evaluate (cong (S.map g) Reader.i) Reader.j
        ≡ cong (cong (evaluate ∘ fst)) Actual.actual-complete
          ∙ congFunct (evaluate ∘ fst) total-first total-last
    component evaluate = CompositionLaw.pole-composition fst evaluate total-first total-last Actual.actual-complete

  top :
    cong (cong (λ frame → frame S.top)) Actual.actual-projection
    ≡ (cong (cong (λ d → fst (R.embed d) S.top)) H
        ∙ congFunct (λ d → fst (R.embed d) S.top) first last)
      ∙ sym (congFunct (λ frame → frame S.top) (cong (S.map g) Reader.i) Reader.j)
  top = right-solve _ _ _ (component (λ frame → frame S.top) ∙ normalize (λ d → d .fst))

  bottom :
    cong (cong (λ frame → frame S.bottom)) Actual.actual-projection
    ≡ (cong (cong (λ d → fst (R.embed d) S.bottom)) H
        ∙ congFunct (λ d → fst (R.embed d) S.bottom) first last)
      ∙ sym (congFunct (λ frame → frame S.bottom) (cong (S.map g) Reader.i) Reader.j)
  bottom = right-solve _ _ _ (component (λ frame → frame S.bottom) ∙ normalize (λ d → d .snd .fst))

  outgoing :
    cong (cong (λ frame → frame S.outgoing)) Actual.actual-projection
    ≡ (cong (cong (λ d → fst (R.embed d) S.outgoing)) H
        ∙ congFunct (λ d → fst (R.embed d) S.outgoing) first last)
      ∙ sym (congFunct (λ frame → frame S.outgoing) (cong (S.map g) Reader.i) Reader.j)
  outgoing = right-solve _ _ _ (component (λ frame → frame S.outgoing) ∙ normalize (λ d → d .snd .snd .fst))

  incoming :
    cong (cong (λ frame → frame S.incoming)) Actual.actual-projection
    ≡ (cong (cong (λ d → fst (R.embed d) S.incoming)) H
        ∙ congFunct (λ d → fst (R.embed d) S.incoming) first last)
      ∙ sym (congFunct (λ frame → frame S.incoming) (cong (S.map g) Reader.i) Reader.j)
  incoming = right-solve _ _ _ (component (λ frame → frame S.incoming) ∙ normalize (λ d → sym (d .snd .snd .snd .fst)))
