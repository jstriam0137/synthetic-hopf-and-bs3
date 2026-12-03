{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMSquarefreeBarRows where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (false; true)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask; emptyMask)
import HopfInvariantOne.Geometry.EMAdmissibleBarFaces as Bar
import HopfInvariantOne.Geometry.EMSquarefreeCoproduct as C
import HopfInvariantOne.Geometry.EMSquarefreeExternalTerms as E
import HopfInvariantOne.Geometry.EMSquarefreeSlotContexts as Context
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon

open import HopfInvariantOne.Geometry.SquarefreeSlotBranches public using (module Rows)

module At (n : ℕ) where
  module B = Bar.At n
  module D = Context.At n
  module M = D.M
  private
    empty-class : {l : ℕ} (ks : V.Vec ℕ l) (v : M.S.family ks) → ( _ , M.S.product ks v (emptyMask l)) ≡ Mon.At.P.one M.G.X
    empty-class V.[] v = refl
    empty-class (k V.∷ ks) v = empty-class ks (v .snd)
    first : (s : ℕ) (a : B.EMs (suc s)) (j : F.Fin s) → B.face F.zero a j ≡ a (F.suc j)
    first zero a ()
    first (suc s) a j = refl
  module In {l : ℕ} (ks : V.Vec ℕ l) (v : M.S.family ks) (laws : M.primitive-family ks v) where
    module Ctx = D.In ks v laws
    module R = Rows l
    module Paint (P : Type₀) where
      module T = Context.Tag P
      value : ∀ {s} → R.Row s → (P → B.EMs s) → T.Class
      value V.[] f = T.A.P.one
      value (m V.∷ ms) f = T.A.raw (T.pull (λ x → f x F.zero) (Ctx.word m)) (value ms (λ x j → f x (F.suc j)))
      unital : ∀ {s} (ms : R.Row s) (f : P → B.EMs (suc s)) → value (emptyMask l V.∷ ms) f ≡ value ms (λ x j → f x (F.suc j))
      unital ms f = cong (λ u → T.A.raw (T.pull (λ x → f x F.zero) u) (value ms (λ x j → f x (F.suc j)))) (empty-class ks v)
        ∙ T.A.idl _
    natural : {P Q : Type₀} (g : P → Q) {s : ℕ} (ms : R.Row s) (f : Q → B.EMs s) →
      Context.Tag.pull P g (Paint.value Q ms f) ≡ Paint.value P ms (λ x → f (g x))
    natural g V.[] f = refl
    natural {P} g (m V.∷ ms) f = Context.Tag.pull-raw P g _ _ ∙ cong₂ (Mon.At.raw P)
      (Context.Tag.composite P g (λ x → f x F.zero) (Ctx.word m)) (natural g ms (λ x j → f x (F.suc j)))
    module On (P : Type₀) (Vg : AbGroup ℓ-zero) where
      module T = Paint P
      module L = Context.Tag.Read P Vg
      module H = Ctx.On P Vg using (merge)
      formula : ∀ {s} (ρ : L.Coordinates) (i : F.Fin (suc (suc s))) (ms : R.Row s) (f : P → B.EMs (suc s)) →
        L.read ρ (T.value ms (λ x → B.face i (f x))) ≡ R.sum i ms Vg (λ t → L.read ρ (T.value (R.output i ms t) f))
      formula {s} ρ F.zero ms f = cong (L.read ρ) (cong (T.value ms) (funExt λ x → funExt (first s (f x))) ∙ sym (T.unital ms f))
      formula ρ (F.suc i) V.[] f = cong (L.read ρ) (sym (T.unital V.[] f))
      formula {suc s} ρ (F.suc F.zero) (m V.∷ ms) f = cong (L.read ρ) (cong (Mon.At.raw P head)
        (cong (T.value ms) (funExt λ x → funExt (first s (λ j → f x (F.suc j)))))) ∙ H.merge ρ left right m tail
        where
        left right : P → B.X
        left x = f x F.zero
        right x = f x (F.suc F.zero)
        head tail : T.T.Class
        head = Context.Tag.pull P (λ x → M.G.add (left x , right x)) (Ctx.word m)
        tail = T.value ms (λ x j → f x (F.suc (F.suc j)))
      formula ρ (F.suc (F.suc i)) (m V.∷ ms) f = formula (L.prefix ρ (Context.Tag.pull P (λ x → f x F.zero) (Ctx.word m))) (F.suc i) ms (λ x j → f x (F.suc j))
    module Geometric (s : ℕ) (Vg : AbGroup ℓ-zero) where
      module T = Context.Tag (B.P.Loops (suc s))
      module L = T.Read Vg
      module Fm = On (B.P.Loops (suc s)) Vg
      formula : (ρ : L.Coordinates) (i : F.Fin (suc (suc s))) (ms : R.Row s) →
        L.read ρ (T.pull (B.P.face i) (Paint.value (B.P.Loops s) ms (B.decode s)))
        ≡ R.sum i ms Vg (λ t → L.read ρ (Paint.value (B.P.Loops (suc s)) (R.output i ms t) (B.decode (suc s))))
      formula ρ i ms = cong (L.read ρ) (natural (B.P.face i) ms (B.decode s)
        ∙ cong (Paint.value (B.P.Loops (suc s)) ms) (funExt λ x → funExt (B.commutes s i x))) ∙ Fm.formula ρ i ms (B.decode (suc s))
