{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveBlockFibers where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; false≢true)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Vec.Base as V
import Cubical.Data.FinData as F
import Cubical.Data.Empty as E
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
import HopfInvariantOne.Algebra.SquarefreeBlockRoutes as Route
import HopfInvariantOne.Algebra.SquarefreeBlockCoefficient as Slots
import HopfInvariantOne.Geometry.ProjectiveBlockMonoid as Monoid
import HopfInvariantOne.Geometry.ProjectiveMaskInput as Input
import HopfInvariantOne.Geometry.ProjectiveBlockExpansion as Expansion
import HopfInvariantOne.Serre.BorelEMMonomialValues as M

module At (Y : Type₀) (b : ℕ) where
  module R = Route.With b using (Route; assign)
  module B = Expansion.At Y b using (local; module L)
  module L = Input.Lookup Y using (leaf)
  private
    module S = Monoid.At Y using (source)
    module T = M.At Y using (raw; module P; idl; idr)
    hit : ∀ {s} (j : F.Fin s) u → S.source j u j ≡ u
    hit F.zero u = refl
    hit (F.suc j) u = hit j u
    miss : ∀ {s} (j i : F.Fin s) u → (j ≡ i → E.⊥) → S.source j u i ≡ T.P.one
    miss F.zero F.zero u ne = E.rec (ne refl)
    miss F.zero (F.suc i) u ne = refl
    miss (F.suc j) F.zero u ne = refl
    miss (F.suc j) (F.suc i) u ne = miss j i u (λ e → ne (cong F.suc e))

    shift : ∀ {l} {m : Mask l} (h : Bool) → Slots.At.Slot l m → Slots.At.Slot (suc l) (h , m)
    shift h (i , e) = F.suc i , e
    unshift : ∀ {l} {m : Mask l} (h : Bool) (x y : Slots.At.Slot l m) → shift h x ≡ shift h y → x ≡ y
    unshift h x y e = Σ≡Prop (λ _ → isSetBool _ _) (F.injSucFin (cong fst e))

  vacant : ∀ {l} (ks : V.Vec ℕ l) (v : B.L.family ks) (m : Mask l) (r : R.Route m) (i : F.Fin b)
    → ((x : Slots.At.Slot l m) → R.assign m r x ≡ i → E.⊥) → B.local ks v m r i ≡ T.P.one
  vacant V.[] v tt r i ne = refl
  vacant (k V.∷ ks) v (false , m) r i ne = vacant ks (v .snd) m r i (λ x → ne (shift false x))
  vacant (k V.∷ ks) v (true , m) (j , r) i ne = cong₂ T.raw (miss j i (k , v .fst) (ne (F.zero , refl)))
    (vacant ks (v .snd) m r i (λ x → ne (shift true x))) ∙ T.idl T.P.one

  singleton : ∀ {l} (ks : V.Vec ℕ l) (v : B.L.family ks) (m : Mask l) (r : R.Route m) (x : Slots.At.Slot l m)
    → ((y : Slots.At.Slot l m) → R.assign m r y ≡ R.assign m r x → y ≡ x)
    → B.local ks v m r (R.assign m r x) ≡ L.leaf ks v (x .fst)
  singleton V.[] v tt r (() , e) only
  singleton (k V.∷ ks) v (false , m) r (F.zero , e) only = E.rec (false≢true e)
  singleton (k V.∷ ks) v (false , m) r (F.suc x , e) only = singleton ks (v .snd) m r (x , e)
    (λ y h → unshift false y (x , e) (only (shift false y) h))
  singleton (k V.∷ ks) v (true , m) (j , r) (F.zero , e) only = cong₂ T.raw (hit j (k , v .fst))
    (vacant ks (v .snd) m r j (λ y h → F.snotz (cong fst (only (shift true y) h)))) ∙ T.idr (k , v .fst)
  singleton (k V.∷ ks) v (true , m) (j , r) (F.suc x , e) only = cong₂ T.raw
    (miss j (R.assign m r (x , e)) (k , v .fst) (λ h → F.znots (cong fst (only (F.zero , refl) h))))
    (singleton ks (v .snd) m r (x , e) (λ y h → unshift true y (x , e) (only (shift true y) h)))
    ∙ T.idl (L.leaf ks (v .snd) x)
