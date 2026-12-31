{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimProjectionDegree where

-- A suspension mapped by the projected rim can be a suspension
-- on S⁴ only if its double is zero. Read the second component
-- of ΩS⁴ ≃ S³ × ΩS⁷, where the lifted rim has degree ±2.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module RimProjectionFromDegree where
  -- A degree-two obstruction on the adjoint rules out a nonzero
  -- suspended input of odd order at any level.

  private module RimLoopNatural where
    open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
    open import Cubical.HITs.Susp using (merid; toSusp; suspFun; suspFun∙)
    open import Cubical.Homotopy.Loopspace using (Ω→)
    abstract
        natural : {A B : Pointed₀} (f : A →∙ B) (x : typ A) →
          fst (Ω→ (suspFun∙ (fst f))) (toSusp A x) ≡ toSusp B (fst f x)
        natural {A} {B} f x = doubleCompPath≡compPath _ _ _
          ∙ sym (lUnit _) ∙ sym (rUnit _)
          ∙ cong-∙ (suspFun (fst f)) (merid x) (sym (merid (pt A)))
          ∙ cong (λ z → merid (fst f x) ∙ sym (merid z)) (snd f)

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  open import Cubical.HITs.Susp using (toSusp; toSuspPointed; suspFun∙; suspFunComp)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω→; Ω→∘)
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; bot□)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInIm; isSurjective)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.EtaPre using (module With)
  open import SevenFibreHopf using (module Adj)
  open import SuspendedClasses using (normalize)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.HITs.Sn using (sphereConnected)
  open import CellObstruction using (pointed; Degree; module Arithmetic)
  open RimLoopNatural using (natural)

  Reads : (S₊∙ 7 →∙ S₊∙ 4) → (S₊∙ 6 →∙ S₊∙ 6) → Type₀
  Reads a t = (x : S₊ 6) (y : S₊ 3) → fst (Ω→ a) (toSusp (S₊∙ 6) x) ≡ toSusp (S₊∙ 3) y →
      toSusp (S₊∙ 6) (fst t x) ≡ refl

  module On (n : ℕ) (a : S₊∙ 7 →∙ S₊∙ 4) (t : S₊∙ 6 →∙ S₊∙ 6)
      (sign : Degree 6 (suspFun∙ (fst t)) 2) (reads : Reads a t) where
    r = suspFun∙ (fst t)
    B = π'Gr (suc n) (S₊∙ 7)
    D = π'Gr n (S₊∙ 3)
    E = suspMapπ'Hom {A = S₊∙ 3} n
    rise = suspMapπ'Hom {A = S₊∙ 6} n
    post = π'∘∙Hom (suc n) a

    private
      module L = Adj (S₊∙ 6) n

      abstract
        tested : (u : S₊∙ (suc n) →∙ S₊∙ 6) (z : S₊∙ (suc n) →∙ S₊∙ 3) →
          a ∘∙ suspFun∙ (fst u) ≡ suspFun∙ (fst z) →
          ST.∣ r ∘∙ suspMap n u ∣₂ ≡ 1π' (suc (suc n))
        tested u z p = cong ST.∣_∣₂ (cong (r ∘∙_) (sym (normalize n u)))
          ∙ SuspendedClasses.pointed (isConnectedSubtr 3 5 (sphereConnected 7))
              (r ∘∙ suspFun∙ (fst u)) (suspFun∙ (fst (t ∘∙ u))) (sym (suspFunComp (fst t) (fst u)))
          ∙ cong ST.∣_∣₂ (normalize n (t ∘∙ u) ∙ bot□ n (t ∘∙ u))
          ∙ cong (fst L.up) (pointed (toSuspPointed (S₊∙ 6) ∘∙ (t ∘∙ u))
              T.∣ refl , funExt vanish ∣₁) ∙ IsGroupHom.pres1 (snd L.up)
          where
          vanish : (x : S₊ (suc n)) → toSusp (S₊∙ 6) (fst t (fst u x)) ≡ refl
          vanish x = reads (fst u x) (fst z x) (cong (fst (Ω→ a)) (sym (natural u x))
             ∙ sym (Ω→∘ a (suspFun∙ (fst u)) (toSusp (S₊∙ (suc n)) x))
             ∙ cong (λ h → fst (Ω→ h) (toSusp (S₊∙ (suc n)) x)) p ∙ natural z x)

        double : (u : S₊∙ (suc n) →∙ S₊∙ 6) (z : S₊∙ (suc n) →∙ S₊∙ 3) →
          ST.∣ a ∘∙ suspMap n u ∣₂ ≡ ST.∣ suspMap n z ∣₂ →
          pos 2 ℤ[ B ]· ST.∣ suspMap n u ∣₂ ≡ 1π' (suc (suc n))
        double u z p = T.rec (ST.squash₂ _ _) (λ eq →
          cong (λ l → pos l ℤ[ B ]· ST.∣ suspMap n u ∣₂) (sym (fst (snd sign)))
          ∙ Arithmetic.positive B _ (fst sign) (sym (cong (fst by) (snd (snd sign))
            ∙ homPresℤ· by ST.∣ idfun∙ _ ∣₂ (fst sign) ∙ cong (fst sign ℤ[ B ]·_)
                (cong ST.∣_∣₂ (∘∙-idʳ (suspMap n u)))) ∙ tested u z
                  (cong (a ∘∙_) (normalize n u) ∙ eq ∙ sym (normalize n z))))
          (Iso.fun (ST.PathIdTrunc₀Iso {a = a ∘∙ suspMap n u} {b = suspMap n z}) p)
          where
          by : GroupHom (π'Gr 6 (S₊∙ 7)) B
          by = With.At.by u (S₊∙ 7)

        at : (u : π' (suc n) (S₊∙ 6)) (z : fst D) →
          fst post (fst rise u) ≡ fst E z → pos 2 ℤ[ B ]· fst rise u ≡ 1π' (suc (suc n))
        at = ST.elim2 (λ _ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) double

    abstract
      suspended : (x : fst B) → isInIm rise x → isInIm E (fst post x) →
        pos 2 ℤ[ B ]· x ≡ 1π' (suc (suc n))
      suspended x e im = (T.rec2 (ST.squash₂ _ _)
        (λ { (u , l) (z , p) → cong (pos 2 ℤ[ B ]·_) (sym l) ∙ at u z (cong (fst post) l ∙ sym p) })
        e im)

      kernel : isSurjective rise → (x : fst B) → isInIm E (fst post x) →
        pos 2 ℤ[ B ]· x ≡ 1π' (suc (suc n))
      kernel onto x = suspended x (onto x)

open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos; abs)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Degree using (degreeSusp)
open import Cubical.HITs.Susp using (toSusp; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (isInIm; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (fiber-inclusion; loop-fiber-projection)
open import QuaternionicAxes using (module M; module Split; q; π₁; π₂)
open import CellObstruction using (Degree)
import QuaternionicRim as Lift
import QuaternionicDegree
import DegreeMagnitude
module Test = RimProjectionFromDegree

a : S₊∙ 7 →∙ S₊∙ 4
a = fiber-inclusion M.bottom ∘∙ M.rim

private
  abstract
    looped : (x : S₊ 6) → fst Lift.w x ≡ fst (Ω→ a) (toSusp (S₊∙ 6) x)
    looped x = cong (λ h → fst h (fst (Ω→ M.rim) (toSusp (S₊∙ 6) x)))
      (loop-fiber-projection 1 M.bottom)
      ∙ sym (Ω→∘ (fiber-inclusion M.bottom) M.rim (toSusp (S₊∙ 6) x))

  module Axis (v : Lift.Lift) where
    t = π₂ ∘∙ fst v
    r : S₊∙ 7 →∙ S₊∙ 7
    r = suspFun∙ (fst t)
    abstract
      sign : Degree 6 r 2
      sign = DegreeMagnitude.sign 6 r (cong abs (sym (degreeSusp 6 (fst t))) ∙ QuaternionicDegree.degree-two v)

      reads : (x : S₊ 6) (y : S₊ 3) → fst (Ω→ a) (toSusp (S₊∙ 6) x) ≡ toSusp (S₊∙ 3) y →
        toSusp (S₊∙ 6) (fst t x) ≡ refl
      reads x y h = cong snd (sym (retEq E z) ∙ cong (invEq E) p ∙ retEq E (y , refl))
        where
        E : (S₊ 3 × typ (Ω (S₊∙ 7))) ≃ typ (Ω (S₊∙ 4))
        E = Split.map , Split.equiv
        z : S₊ 3 × typ (Ω (S₊∙ 7))
        z = fst π₁ (fst (fst v) x) , toSusp (S₊∙ 6) (fst t x)
        p : Split.map z ≡ Split.map (y , refl)
        p = cong (λ g → fst g x) (snd v) ∙ looped x ∙ h
          ∙ lUnit _ ∙ cong (_∙ toSusp (S₊∙ 3) y) (sym (snd (Ω→ q)))

module On (n : ℕ) where
  B = π'Gr (suc n) (S₊∙ 7)
  E = suspMapπ'Hom {A = S₊∙ 3} n
  rise = suspMapπ'Hom {A = S₊∙ 6} n
  post = π'∘∙Hom (suc n) a

  abstract
    suspended : (x : fst B) → isInIm rise x → isInIm E (fst post x) →
      pos 2 ℤ[ B ]· x ≡ 1π' (suc (suc n))
    suspended x e im = T.rec (ST.squash₂ _ _) (λ v →
      Test.On.suspended n a (Axis.t v) (Axis.sign v) (Axis.reads v) x e im) Lift.exists

    kernel : isSurjective rise → (x : fst B) → isInIm E (fst post x) →
      pos 2 ℤ[ B ]· x ≡ 1π' (suc (suc n))
    kernel onto x = suspended x (onto x)
