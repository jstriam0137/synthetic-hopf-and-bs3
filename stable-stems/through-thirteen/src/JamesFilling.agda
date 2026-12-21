{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesFilling where

-- Vary the nullhomotopies of the actual quadratic and cubic attaching
-- composites by loops on the bottom S⁴. Both variations read as E.
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; symDistr; assoc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; ∙Π)
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import SevenFibreHopf using (module Adj)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import HigherStems.TodaNullVariation using (module Adjunct)
open import StemSeven.JamesMixedBoundary using (Cone)
open import StemSeven.JamesBoundary using (third-attaching)
open import HopfKernel.Brunerie using (module Quaternionic)
import StemSeven.JamesReading as J
import FiveCoextensionCell
import MeridianTranslation as M
open ST using (∣_∣₂)

module InDegree (n : ℕ) where

  E = suspMapπ'Hom {A = S₊∙ 4} (suc n)
  A = π'Gr (suc (suc n)) (S₊∙ 5)

  module Adjuncts = Adjunct (S₊∙ (suc n)) (S₊∙ 4)
  Loop = const∙ (S₊∙ (suc n)) (S₊∙ 4) ≡ const∙ _ _
  module Y = GroupStr (snd A)
  X = π'Gr (suc n) (S₊∙ 4)

  private
    module L = Adj (S₊∙ 4) (suc n)

  module Read {D : Type₀} (i : S₊ 4 → D) (f : (D , i north) →∙ Ω (S₊∙ 5))
      (base : (x : S₊ 4) → fst f (i x) ≡ fst (toSuspPointed (S₊∙ 4)) x) where
      module S = M.Strict {n} (S₊∙ 4) i
      u = compGroupHom (π'∘∙Hom (suc n) f) L.up
      opaque
        mark : (v : S₊∙ (suc (suc n)) →∙ S₊∙ 4) → fst u ∣ S.j ∘∙ v ∣₂ ≡ fst E ∣ v ∣₂
        mark v = cong (fst L.up) (cong ∣_∣₂ (sym (∘∙-assoc f S.j v)
          ∙ cong (_∘∙ v) (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt base))))
          ∙ sym (cong ∣_∣₂ (bot□ {A = S₊∙ 4} (suc n) v))

        change : (r : Loop) (v w : S₊∙ (suc (suc n)) →∙ (D , i north)) →
          w ≡ ∙Π (S.j ∘∙ Adjuncts.map r) v →
          fst u ∣ w ∣₂ ≡ fst E ∣ Adjuncts.map r ∣₂ Y.· fst u ∣ v ∣₂
        change r v w t = cong (fst u) (cong ∣_∣₂ t)
          ∙ IsGroupHom.pres· (snd u) ∣ S.j ∘∙ Adjuncts.map r ∣₂ ∣ v ∣₂
          ∙ cong (Y._· fst u ∣ v ∣₂) (mark (Adjuncts.map r))


  -- Quadratic attaching map, pointed filling.
  module AlongTwo (a : S₊∙ (suc n) →∙ S₊∙ 7) where
    module W = Quaternionic
    Null = W.w ∘∙ a ≡ const∙ _ _
    private
      bottom : S₊ 4 → typ J.stage
      bottom = P.inr
      module S = M.Strict {n} (S₊∙ 4) bottom
      module C = FiveCoextensionCell.Along a
      module U = M.At {n} J.stage
      t = W.w ∘∙ a
      cap : S₊ (suc n) → typ (S₊∙ 4)
      cap x = fold⋁ (J.J₂.W (sphere→Join 3 3 (fst a x)))
      edge : (x : S₊ (suc n)) → P.inl tt ≡ bottom (cap x)
      edge x = P.push (sphere→Join 3 3 (fst a x))

      line : Null → S₊ (suc n) → pt J.stage ≡ P.inl tt
      line p x = cong (fst (C.Fill.lift p)) (merid x)

      opaque
        frame : (p : Null) → C.Fill.lift p ≡ U.suspension (line p)
        frame p = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x k) → refl }) , refl)

        slide : (p : Null) (r : Loop) (x : S₊ (suc n)) (e : cap x ≡ fst t x) →
          let l = λ (q : Null) → cong bottom (sym (e ∙ cong (λ z → fst z x) q)) ∙ sym (edge x)
          in l (p ∙ sym r) ≡ cong bottom (S.at r x) ∙ l p
        slide p r x e =
          cong (λ z → cong bottom (sym (e ∙ z)) ∙ sym (edge x))
            (cong-∙ (λ z → fst z x) p (sym r))
          ∙ cong (λ z → cong bottom (sym z) ∙ sym (edge x)) (assoc e t₀ r₀)
          ∙ cong (_∙ sym (edge x)) (cong (cong bottom) (symDistr (e ∙ t₀) r₀)
            ∙ cong-∙ bottom (sym r₀) (sym (e ∙ t₀))) ∙ sym (assoc (cong bottom (sym r₀)) (cong bottom (sym (e ∙ t₀))) (sym (edge x)))
          where
          t₀ : fst t x ≡ north
          t₀ = cong (λ z → fst z x) p
          r₀ : Path (S₊ 4) north north
          r₀ = sym (S.at r x)

        shifted : (p : Null) (r : Loop) (x : S₊ (suc n)) →
          line (p ∙ sym r) x ≡ cong bottom (S.at r x) ∙ line p x
        shifted p r x = slide p r x _

    opaque
      slide-map : (p : Null) (r : Loop) →
          C.Fill.lift (p ∙ sym r) ≡ ∙Π (S.j ∘∙ Adjuncts.map r) (C.Fill.lift p)
      slide-map p r = frame (p ∙ sym r) ∙ cong U.suspension (funExt (shifted p r))
          ∙ S.prepend (line p) r
          ∙ cong (∙Π (S.j ∘∙ Adjuncts.map r)) (sym (frame p))

  -- Cubic attaching map, unpointed filling.
  module AlongThree (a : S₊∙ (suc n) →∙ S₊∙ 11) where
    Null = (x : S₊ (suc n)) → fst third-attaching (fst a x) ≡ pt J.stage
    bottom : S₊ 4 → typ J.stage
    bottom = P.inr
    i : S₊ 4 → Cone
    i x = P.inr (bottom x)
    D : Pointed₀
    D = Cone , i north
    module S = M.Strict {n} (S₊∙ 4) i
    module U = M.At {n} D

    line : Null → S₊ (suc n) → pt D ≡ P.inl tt
    line p x = sym (P.push (fst a x) ∙ cong P.inr (p x))

    y : Null → S₊∙ (suc (suc n)) →∙ D
    y p = U.suspension (line p)
    move : Null → Loop → Null
    move p r x = p x ∙ cong bottom (sym (S.at r x))

    private
      opaque
        shifted : (p : Null) (r : Loop) (x : S₊ (suc n)) →
          line (move p r) x ≡ cong i (S.at r x) ∙ line p x
        shifted p r x = cong sym (cong (P.push (fst a x) ∙_)
          (cong-∙ P.inr (p x) (cong bottom (sym (S.at r x))))
          ∙ assoc (P.push (fst a x)) (cong P.inr (p x)) (cong i (sym (S.at r x))))
          ∙ symDistr (P.push (fst a x) ∙ cong P.inr (p x)) (cong i (sym (S.at r x)))

    opaque
      slide-map : (p : Null) (r : Loop) →
          y (move p r) ≡ ∙Π (S.j ∘∙ Adjuncts.map r) (y p)
      slide-map p r = cong U.suspension (funExt (shifted p r)) ∙ S.prepend (line p) r
