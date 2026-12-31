{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RestrictRow where

-- Evaluate a row on any target with a lower cohomological bound.
-- For the transgression test the target is just a sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; Bool→Type×; _and_)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _<ᵇ_; +-assoc; discreteℕ; inj-m+; injSuc)
open import Cubical.Relation.Nullary using (Dec) renaming (yes to equal; no to apart)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout using (cofib∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Algebra.AdmissibleWords using (degree)
import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Cells
import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
open import SteenrodChains
open import SteenrodBasisCoverage using (True; valid)
open import AdamsTerms using (H; module At)
open import FreeSteenrodLayer using (module Layer)
import SteenrodShift as Move
open IsGroupHom

module AtLayer (P : Profile) (b u : ℕ) where
  module E = Layer P (suc b) using (L; expression; term; fundamental; module C)
  k = b + u
  d = 2 + k
  test : ℕ → Key → Bool
  test a (i # w) = good P u (i # w) and (shift P i <ᵇ a)

  private
    module Evaluate {C : Pointed₀} (z : C →∙ E.L) where
      h = coHomHom∙ {G = ℤ/2} d z
      module U = Move.On {0} {d} {E.L} {C} (Move.pull z d)
      module R = At.R C
      module V = AbGroupStr (snd (H C d))

      erase : (i : ℕ) (w : Word) → True (good P u (i # w)) → shift P i ≤ u →
        ((x : fst (H C (2 + (b + shift P i)))) → x ≡ 0ₕ∙ _) → fst h (E.term u (i # w)) ≡ V.0g
      erase i w yes bound small = R.faithful d _ _
        (U.word m w (≤-+ˡ {k = 2 + b} bound)
          (E.fundamental i) d path ≤-refl (E.term u (i # w)) (E.C.actual u (i # w) value)
         ∙ cong (R.Words.evaluate w)
           (cong (fst (R.embed m)) (small _) ∙ pres1 (snd (R.embed m)))
         ∙ At.A.unit C w ∙ sym (pres1 (snd (R.embed d))))
        where
        m = 2 + (b + shift P i)
        value = snd (valid P u (i # w) yes)
        path : Reduced.output m w ≡ d
        path = Stable.output-degree m w ∙ sym (+-assoc (2 + b) (shift P i) (degree w))
             ∙ cong (2 + b +_) value

  module On (a : ℕ) (bound : a ≤ u) {C : Pointed₀}
    (small : (i : ℕ) → shift P i < a → (x : fst (H C (2 + (b + shift P i)))) → x ≡ 0ₕ∙ _)
    (z : C →∙ E.L) where
    private
      h = coHomHom∙ {G = ℤ/2} d z
      module V = AbGroupStr (snd (H C d))

      term : (t : Key) → True (test a t) → fst h (E.term u t) ≡ V.0g
      term (i # w) yes = Evaluate.erase z i w (fst pair)
        (≤-trans (<-weaken ok) bound) (small i ok)
        where
        pair = Bool→Type× (good P u (i # w)) (shift P i <ᵇ a) yes
        ok : shift P i < a
        ok = <ᵗ→< (snd pair)

    abstract
      vanishes : (l : Chain) → True (all (test a) l) → fst h (E.expression u l) ≡ V.0g
      vanishes [] _ = pres1 (snd h)
      vanishes (t ∷ l) ok = pres· (snd h) _ _
        ∙ cong₂ V._+_ (term t (fst (Bool→Type× (test a t) (all (test a) l) ok)))
            (vanishes l (snd (Bool→Type× (test a t) (all (test a) l) ok))) ∙ V.+IdL _

      leading : (t : Key) (l : Chain) → True (all (test a) l) →
        fst h (E.expression u (t ∷ l)) ≡ fst h (E.term u t)
      leading t l ok = pres· (snd h) _ _
        ∙ cong (fst h (E.term u t) V.+_) (vanishes l ok) ∙ V.+IdR _

  abstract
    on-sphere : (l : Chain) → True (all (test u) l) →
      (z : S₊∙ d →∙ E.L) → coHomFun∙ d z (E.expression u l) ≡ 0ₕ∙ d
    on-sphere l e z = On.vanishes u ≤-refl {S₊∙ d} smaller z l e
      where
      smaller : (i : ℕ) → shift P i < u → (x : fst (H (S₊∙ d) (2 + (b + shift P i)))) → x ≡ 0ₕ∙ _
      smaller i h = Initial.Initial.other-degree (suc k) (suc (b + shift P i))
        (<→≢ (suc-≤-suc (suc-≤-suc (<-+ˡ h))))

    on-cone : (a : ℕ) → a < u → (f : S₊∙ (suc k) →∙ S₊∙ (2 + (b + a))) →
      (z : cofib∙ (fst f) →∙ E.L) → (t : Key) (l : Chain) → True (all (test a) l) →
      coHomFun∙ d z (E.expression u (t ∷ l)) ≡ coHomFun∙ d z (E.term u t)
    on-cone a h f z = On.leading a (<-weaken h) {cofib∙ (fst f)} smaller z
      where
      smaller : (i : ℕ) → shift P i < a →
        (x : fst (H (cofib∙ (fst f)) (2 + (b + shift P i)))) → x ≡ 0ₕ∙ _
      smaller i j = Cells.At.vanishes k (suc (b + a)) f (b + shift P i)
        (<→≢ (suc-≤-suc (<-+ˡ (<-trans j h)))) (<→≢ (suc-≤-suc (suc-≤-suc (<-+ˡ j))))

  -- On a two-cell cone keep exactly the terms at the bottom
  -- degree. This permits the detecting operation to occur anywhere
  -- in a row, with irrelevant terms above as well as below it.
  private
    keep : {i j : ℕ} → Dec (i ≡ j) → Key → Chain → Chain
    keep (equal _) t l = t ∷ l
    keep (apart _) t l = l

  retain : ℕ → Chain → Chain
  retain a [] = []
  retain a ((i # w) ∷ l) = keep (discreteℕ (shift P i) a) (i # w) (retain a l)

  module Cone (a : ℕ) (f : S₊∙ (suc k) →∙ S₊∙ (2 + (b + a)))
    (z : cofib∙ (fst f) →∙ E.L) where
    private
      C = cofib∙ (fst f)
      open Evaluate z using (h; module V; erase)

      step : (i : ℕ) (w : Word) (l : Chain) → True (test u (i # w)) →
        (e : Dec (shift P i ≡ a)) →
        fst h (E.term u (i # w)) V.+ fst h (E.expression u l)
        ≡ fst h (E.expression u (keep e (i # w) l))
      step i w l ok (equal p) = sym (pres· (snd h) (E.term u (i # w)) (E.expression u l))
      step i w l ok (apart p) = cong (V._+ fst h (E.expression u l))
        (erase i w (fst proof) (<-weaken less) off) ∙ V.+IdL _
        where
        proof = Bool→Type× (good P u (i # w)) (shift P i <ᵇ u) ok
        less : shift P i < u
        less = <ᵗ→< (snd proof)
        off : (x : fst (H C (2 + (b + shift P i)))) → x ≡ 0ₕ∙ _
        off = Cells.At.vanishes k (suc (b + a)) f (b + shift P i)
          (<→≢ (suc-≤-suc (<-+ˡ less))) (λ e → p (inj-m+ {m = b} (injSuc (injSuc e))))

    abstract
      project : (l : Chain) → True (all (test u) l) →
        fst h (E.expression u l) ≡ fst h (E.expression u (retain a l))
      project [] ok = refl
      project ((i # w) ∷ l) ok = pres· (snd h) (E.term u (i # w)) (E.expression u l)
        ∙ cong (fst h (E.term u (i # w)) V.+_) (project l (snd pair))
        ∙ step i w (retain a l) (fst pair) (discreteℕ (shift P i) a)
        where
        pair : True (test u (i # w)) × True (all (test u) l)
        pair = Bool→Type× (test u (i # w)) (all (test u) l) ok

      single : (l : Chain) → True (all (test u) l) →
        (t : Key) → retain a l ≡ t ∷ [] →
        fst h (E.expression u l) ≡ fst h (E.term u t)
      single l ok t e = project l ok ∙ cong (λ r → fst h (E.expression u r)) e
        ∙ pres· (snd h) (E.term u t) (E.expression u []) ∙ cong (fst h (E.term u t) V.+_) (pres1 (snd h)) ∙ V.+IdR _
