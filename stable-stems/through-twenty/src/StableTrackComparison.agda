{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableTrackComparison where

-- Compare the components of arbitrary paths between maps out of
-- a suspension. Precompose by Σq, suspend evenly and postcompose.
-- The result is independent of the path if the same operation on
-- one higher sphere is zero.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; lCancel; rCancel; assoc; symDistr; cong-∙)
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T

private module TrackRaise where
  -- A loop of sphere maps is killed if its class dies under an
  -- even number of suspensions followed by the indicated map.
  open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun∙; suspFun)
  open ST using (∣_∣₂; ∥_∥₂)

  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import HigherStems.TodaNullVariation using (module Adjunct; module Post)
  open import SuspensionComposition using (S; iterate; module Along)
  import EvenTrackObservation as Observation
  import DiagonalNull as D
  import WhiskeredTrack as Tracks

  private
    module One {X Y Z : Pointed₀} (f : Y →∙ Z) (g : X →∙ Y) where
      E : {A B : Pointed₀} → (A →∙ B) → (Susp∙ (typ A) →∙ Susp∙ (typ B))
      E u = suspFun∙ (fst u)
      abstract
        back : {W : Type₀} (H : (Susp∙ (typ X) →∙ Susp∙ (typ Z)) → W)
          (p q : f ∘∙ g ≡ const∙ _ _) →
          ∣ cong H (D.lift f g p) ∣₂ ≡ ∣ cong H (D.lift f g q) ∣₂ →
          ∣ cong (λ u → H (E u)) p ∣₂ ≡ ∣ cong (λ u → H (E u)) q ∣₂
        back H p q u = Tracks.rebase H _ _ (cong E p) (cong E q) u

  module At (n d : ℕ) where
    private
      X = S n
      Y = S d
      f = const∙ X Y
      g = idfun∙ X
      module A = Observation.At f g
      U = Along.ordinary n d
      module P = Adjunct X Y
      initial : A.Null 0
      initial = ∘∙-idˡ f
      abstract
        unwind : {W : Type₀} (k : ℕ) (H : (S (k + n) →∙ S (k + d)) → W)
          (p q : A.Null 0) →
          ∣ cong H (A.suspend k p) ∣₂ ≡ ∣ cong H (A.suspend k q) ∣₂ →
          ∣ cong (λ z → H (U k z)) p ∣₂ ≡ ∣ cong (λ z → H (U k z)) q ∣₂
        unwind zero H p q t = t
        unwind (suc k) H p q t = unwind k (λ z → H (suspFun∙ (fst z))) p q
          (One.back (A.F k) (A.R k) H (A.suspend k p) (A.suspend k q) t)

    module For (r : ℕ) {W : Pointed₀} (h : S (Observation.double r + d) →∙ W) where
      k = Observation.double r
      post = π'∘∙Hom (suc (k + n)) h
      act : (X →∙ Y) → S (k + n) →∙ W
      act x = h ∘∙ U k x

      abstract
        observed : (p q : A.Null 0) →
          isInKer post (fst (A.raise k) (A.δ 0 p q)) →
          ∣ cong act p ∣₂ ≡ ∣ cong act q ∣₂
        observed p q t = unwind k (h ∘∙_) p q (T.rec (ST.squash₂ _ _) finish proof)
          where
          F : (S (k + n) →∙ S (k + d)) → (S (k + n) →∙ W)
          F = h ∘∙_
          a : F (const∙ _ _) ≡ const∙ _ _
          a = snd (post∘∙ (S (k + n)) h)
          m w : A.Null k
          m = A.suspend k p
          w = A.suspend k q
          module B = Post (S (k + n)) h
          module L = Adjunct (S (k + n)) W
          proof : T.∥ B.loop (sym m ∙ w) ≡ refl ∥₁
          proof = L.null-loop _ (cong ∣_∣₂ (sym (B.natural (sym m ∙ w)))
            ∙ cong (fst post) (A.Pair.formula p q r) ∙ t)
          finish : B.loop (sym m ∙ w) ≡ refl → ∣ cong F m ∣₂ ≡ ∣ cong F w ∣₂
          finish s = cong ∣_∣₂
            (sym (compPathr-cancel (sym a) (cong F m))
              ∙ cong (_∙ sym a) (Tracks.cancel (cong F m ∙ a) (cong F w ∙ a) (Tracks.delta F a m w ∙ s))
              ∙ compPathr-cancel (sym a) (cong F w))

        loops : (z : f ≡ f) → isInKer post (fst (A.raise k) ∣ P.map z ∣₂) →
          ∣ cong act z ∣₂ ≡ ∣ refl ∣₂
        loops z t = Tracks.undo act initial z (observed initial (initial ∙ z)
          (cong (fst post) (cong (fst (A.raise k)) (cong ∣_∣₂ (cong P.map
            (compPathl-cancel (sym initial) z)))) ∙ t))

private module TrackTranslation where
  -- Precomposition by a suspension preserves the group operation on
  -- suspended domains. This allows path comparisons to be based at
  -- the constant map even if neither endpoint is nullhomotopic.
  open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun∙; suspFun)
  open ST using (∣_∣₂; ∥_∥₂)

  open import Cubical.Foundations.Pointed.Homogeneous
  open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π-assoc; ∙Π-lUnit)
  open import SuspendedCofiber using (module Adjunction)
  open import LowMooreAdjoint using (up; down; S; s; up-zero)
  open import WhiskeredTrack using (Kills; via)

  private
    module Law (X Y : Pointed₀) where
      M = S X →∙ Y
      L = X →∙ Ω Y
      add : L → L → L
      fst (add a b) x = fst a x ∙ fst b x
      snd (add a b) = cong₂ _∙_ (snd a) (snd b) ∙ sym (rUnit refl)
      neg : L → L
      neg a = (λ x → sym (fst a x)) , cong sym (snd a)

      mul : M → M → M
      mul x y = up (add (down x) (down y))
      inv : M → M
      inv x = up (neg (down x))
      e : M
      e = const∙ _ _

      abstract
        left : (x : M) → mul (inv x) x ≡ e
        left x = cong up (cong (λ u → add u (down x)) (Iso.ret ΩSuspAdjointIso (neg (down x)))
          ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y → lCancel (fst (down x) y))) ∙ up-zero
        right : (x : M) → mul x (inv x) ≡ e
        right x = cong up (cong (add (down x)) (Iso.ret ΩSuspAdjointIso (neg (down x)))
          ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y → rCancel (fst (down x) y))) ∙ up-zero

  module At (n : ℕ) {X Y : Pointed₀} (q : S₊∙ (suc n) →∙ X) where
    open Law X Y
    private module R = Law (S₊∙ (suc n)) Y
    act : M → R.M
    act x = x ∘∙ s q
    abstract
      hom : (x y : M) → act (mul x y) ≡ ∙Π (act x) (act y)
      hom x y = sym (LowMooreAdjoint.natural (add (down x) (down y)) q)
        ∙ cong up (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ _ → refl)
            ∙ cong₂ R.add (sym (along x)) (sym (along y)))
        ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid z i) → refl }) , refl)
        where
        along : (z : M) → down (act z) ≡ down z ∘∙ q
        along z = Adjunction.lower-natural 1 {S₊∙ (suc n)} {X} {Y} z q

      translate : {k : ℕ} {Z : Pointed₀} (F : R.M → S₊∙ (suc k) →∙ Z)
        (unit : F (act e) ≡ const∙ _ _)
        (pres : (a b : R.M) → F (∙Π a b) ≡ ∙Π (F a) (F b)) →
        Kills (λ x → F (act x)) e → (x : M) → Kills (λ y → F (act y)) x
      translate F unit pres base x =
        via {F = λ y → F (act y)} x (mul (inv x)) (∙Π (F (act x)))
          (λ y → cong (∙Π (F (act x))) (cong F (hom (inv x) y) ∙ pres _ _)
            ∙ ∙Π-assoc _ _ _ ∙ cong (λ z → ∙Π z (F (act y)))
              (sym (cong F (hom x (inv x)) ∙ pres _ _) ∙ cong (λ z → F (act z)) (right x) ∙ unit)
            ∙ ∙Π-lUnit _)
          (subst (Kills (λ y → F (act y))) (sym (left x)) base)

open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun∙; suspFun; suspFunConst)
open ST using (∣_∣₂; ∥_∥₂)

open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; ∙Π; ∙Π∘∙; -Π; ∙Π-lCancel; ∙Π-rCancel; ∙Π-assoc; ∙Π-lUnit)
open import Cubical.Homotopy.Group.SuspensionMap using (isHom-suspMap)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import HigherStems.TodaNullVariation using (module Adjunct; module Pre)
open import SuspensionComposition using (S; iterate; module Along)
open import SuspendedClasses using (normalize)
import EvenTrackObservation as Observation

import WhiskeredTrack as Tracks

private
  module Law (n d : ℕ) where
    E = Along.ordinary n d
    abstract
      preserves : (k : ℕ) (u v : S n →∙ S d) → E k (∙Π u v) ≡ ∙Π (E k u) (E k v)
      preserves zero u v = refl
      preserves (suc k) u v = cong (λ z → suspFun∙ (fst z)) (preserves k u v)
        ∙ normalize (k + n) (∙Π (E k u) (E k v))
        ∙ isHom-suspMap (k + n) (E k u) (E k v)
        ∙ cong₂ ∙Π (sym (normalize (k + n) (E k u))) (sym (normalize (k + n) (E k v)))

      unit : (k : ℕ) → E k (const∙ _ _) ≡ const∙ _ _
      unit zero = refl
      unit (suc k) = cong (λ z → suspFun∙ (fst z)) (unit k) ∙ (λ i → suspFunConst (pt (S (k + d))) i , refl)

module At (n d : ℕ) {X : Pointed₀} (q : S n →∙ X) (r : ℕ)
    {W : Pointed₀} (h : S (Observation.double r + d) →∙ W) where
  module R = TrackTranslation.At n {X} {S d} q
  module G = TrackRaise.At.For (suc n) d r h
  module A = Observation.At (const∙ (S (suc n)) (S d)) (idfun∙ _)
  k = Observation.double r
  M = Susp∙ (typ X) →∙ S d
  act : M → S (k + suc n) →∙ W
  act x = G.act (R.act x)
  Condition = (u : Susp∙ (typ (Susp∙ (typ X))) →∙ S d) →
    isInKer G.post (fst (A.raise k) ∣ u ∘∙ suspFun∙ (fst (suspFun∙ (fst q))) ∣₂)

  module Given (kill : Condition) where
    private
      a = suspFun∙ (fst q)
      P = Susp∙ (typ X)
      b : R.act (const∙ _ _) ≡ const∙ _ _
      b = ΣPathP (refl , sym (rUnit refl))
      abstract
        unit : act (const∙ _ _) ≡ const∙ _ _
        unit = cong G.act b ∙ cong (h ∘∙_) (Law.unit (suc n) d k)
          ∙ snd (post∘∙ (S (k + suc n)) h)
        hom : (u v : S (suc n) →∙ S d) → G.act (∙Π u v) ≡ ∙Π (G.act u) (G.act v)
        hom u v = cong (h ∘∙_) (Law.preserves (suc n) d k u v)
          ∙ ∙Π∘∙ (k + suc n) _ _ h

        base : Tracks.Kills act (const∙ _ _)
        base p = Tracks.rebase G.act (sym b) b (cong R.act p) refl
          (G.loops (Pre.loop a p) (cong (fst G.post)
            (cong (fst (A.raise k)) (cong ∣_∣₂ (Pre.natural a p)))
              ∙ kill (Adjunct.map P _ p))
          ∙ cong ∣_∣₂ (cong (cong G.act) (sym (cong (sym b ∙_) (sym (lUnit b)) ∙ lCancel b))))
    abstract
      same : {x y : M} (p q : x ≡ y) → ∣ cong act p ∣₂ ≡ ∣ cong act q ∣₂
      same {x} = Tracks.compare {F = act} (R.translate G.act unit hom base x)

-- A version for sphere maps, with no change of the source.
module On (n d r : ℕ) {W : Pointed₀} (h : S (Observation.double r + d) →∙ W) where
  module G = TrackRaise.At.For n d r h
  open G public using (act; post; k)
  module A = Observation.At (const∙ (S n) (S d)) (idfun∙ _)
  M = S n →∙ S d
  Condition = (x : fst (A.G 0)) → isInKer post (fst (A.raise k) x)

  module Given (kill : Condition) where
    private
      abstract
        unit : act (const∙ _ _) ≡ const∙ _ _
        unit = cong (h ∘∙_) (Law.unit n d k) ∙ snd (post∘∙ (S (k + n)) h)
        hom : (u v : M) → act (∙Π u v) ≡ ∙Π (act u) (act v)
        hom u v = cong (h ∘∙_) (Law.preserves n d k u v)
          ∙ ∙Π∘∙ (k + n) _ _ h

        base : Tracks.Kills act (const∙ _ _)
        base p = G.loops p (kill ∣ Adjunct.map (S n) (S d) p ∣₂)

        all : (x : M) → Tracks.Kills act x
        all x = Tracks.via {F = act} x (∙Π (-Π x)) (∙Π (act x))
          (λ y → cong (∙Π (act x)) (hom (-Π x) y) ∙ ∙Π-assoc _ _ _
            ∙ cong (λ z → ∙Π z (act y)) (sym (hom x (-Π x))
              ∙ cong act (∙Π-rCancel x) ∙ unit) ∙ ∙Π-lUnit _)
          (subst (Tracks.Kills act) (sym (∙Π-lCancel x)) base)

    abstract
      same : {x y : M} (p q : x ≡ y) → ∣ cong act p ∣₂ ≡ ∣ cong act q ∣₂
      same {x} = Tracks.compare {F = act} (all x)
