{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReflectedCoextension where

-- A coextension has the prescribed pinch value. Under the
-- suspension comparison the pinch changes sign, so desuspend
-- the reflected value before constructing a new coextension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; merid; north; south; invSusp; suspFun; suspFunComp; suspFun∙)
import Cubical.HITs.Pushout.Base as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; IsGroupHom)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import SyntheticGeometry.BS3.SuspensionInversion using (module Stable)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting; connecting∙)
open import SuspendedClasses using (normalize; compose)
open import StemSeven.CellCollapse using (collapse)
import ConeSuspensionBottom
import Toda
open ST using (∣_∣₂)

abstract
  point : {X Y : Pointed₀} → isConnected 3 (typ Y) → (f g : X →∙ Y) →
    fst f ≡ fst g → ∣ f ∣₂ ≡ ∣ g ∣₂
  point {X} c f g p = T.rec (ST.squash₂ _ _) (λ q i → ∣ p i , q i ∣₂)
    (inhabited (isConnectedPathP 1 {A = λ i → p i (pt X) ≡ _}
      (isConnectedPath 2 c _ _) (snd f) (snd g)))

  read : {A B : Pointed₀} (f : A →∙ B) → connecting (fst f) ≡ collapse {u = fst f}
  read f = funExt λ { (P.inl _) → refl ; (P.inr _) → refl ; (P.push _ _) → refl }

  flip : {A : Type} (h : Susp A → Susp A) (s : Susp (Susp A)) →
    invSusp (suspFun (h ∘ invSusp) s) ≡ suspFun h s
  flip {A} h s = cong invSusp (funExt⁻ (suspFunComp h invSusp) s)
    ∙ swap (suspFun invSusp s) ∙ cong (suspFun h) (Stable.negative-identity A s)
    where
    swap : (x : Susp (Susp A)) → invSusp (suspFun h x) ≡ suspFun h (invSusp x)
    swap north = refl
    swap south = refl
    swap (merid _ _) = refl

module Along (m : ℕ) {B : Pointed₀} (f : S₊∙ (suc m) →∙ B) where
  A = S₊∙ (suc m)
  A₁ = S₊∙ (2 + m)
  A₂ = S₊∙ (3 + m)
  u = suspFun∙ (fst f)
  module C = PointedArrow f
  module D = PointedArrow u
  module K = ConeSuspensionBottom.Under f
  e : K.X →∙ D.Cofiber
  e = fst (fst K.equiv) , snd K.equiv
  E = suspMapπ'Hom {A = C.Cofiber} (suc m)
  p = π'∘∙Hom (2 + m) (connecting∙ (fst u))
  image = π'∘∙Hom (2 + m) e
  base = suspMapπ'Hom {A = B} m
  Reflects = (g : A →∙ A) → fst base ∣ f ∘∙ g ∣₂ ≡ 1π' (2 + m) → ∣ f ∘∙ g ∣₂ ≡ 1π' (suc m)
  private
    mirror : A₁ →∙ A₁
    mirror = invSusp , sym (merid (pt A))
    module Lower (g : A →∙ A) = Toda.Triple (idfun∙ B) f g
    module Upper (h : A₁ →∙ A₁) = Toda.Triple (idfun∙ _) u h

    abstract
      adjust : (h : A₁ →∙ A₁) (g : A →∙ A) → suspFun∙ (fst g) ≡ h ∘∙ mirror →
        Upper.Right h → fst base ∣ f ∘∙ g ∣₂ ≡ 1π' (2 + m)
      adjust h g r t = cong ∣_∣₂ (sym (normalize m (f ∘∙ g)) ∙ compose 1 f g
        ∙ cong (u ∘∙_) r ∙ sym (∘∙-assoc u h mirror) ∙ cong (_∘∙ mirror) t
        ∙ constantPointed≡ _ refl)

      top : (h : A₁ →∙ A₁) (q : Upper.Right h)
        (g : A →∙ A) (r : suspFun∙ (fst g) ≡ h ∘∙ mirror) (t : Lower.Right g) →
        fst p (fst image (fst E ∣ Lower.coextension g t ∣₂)) ≡ fst p ∣ Upper.coextension h q ∣₂
      top h q g r t = point (isConnectedSubtr' (suc m) 3 (sphereConnected (3 + m)))
        (connecting∙ (fst u) ∘∙ (e ∘∙ suspMap (suc m) v))
        (connecting∙ (fst u) ∘∙ w) paths
        where
        v : A₁ →∙ C.Cofiber
        v = Lower.coextension g t
        w : A₂ →∙ D.Cofiber
        w = Upper.coextension h q
        a : connecting (fst f) ∘ fst v ≡ fst h ∘ invSusp
        a = cong (_∘ fst v) (read f)
          ∙ cong fst (Lower.lift g t ∙ sym (normalize m g) ∙ r)
        b : connecting (fst u) ∘ fst w ≡ suspFun (fst h)
        b = cong (_∘ fst w) (read u)
          ∙ cong fst (Upper.lift h q ∙ sym (normalize (suc m) h))
        paths : connecting (fst u) ∘ fst e ∘ fst (suspMap (suc m) v) ≡ connecting (fst u) ∘ fst w
        paths = cong (λ j → connecting (fst u) ∘ fst e ∘ fst j) (sym (normalize (suc m) v))
          ∙ funExt (K.top ∘ suspFun (fst v))
          ∙ cong (invSusp ∘_) (sym (suspFunComp (connecting (fst f)) (fst v))
            ∙ cong suspFun a)
          ∙ funExt (flip (fst h)) ∙ sym b

  abstract
    lift-top : isSurjective (suspMapπ'Hom {A = A} m) → Reflects →
      (h : A₁ →∙ A₁) (q : u ∘∙ h ≡ const∙ _ _) →
      T.∥ Σ[ x ∈ fst (π'Gr (suc m) C.Cofiber) ]
        fst p (fst image (fst E x)) ≡ fst p ∣ Upper.coextension h q ∣₂ ∥₁
    lift-top onto reflects h q = T.rec T.squash₁ (λ { (v , t) → step v t }) (onto ∣ h ∘∙ mirror ∣₂)
      where
      Goal : Type
      Goal = T.∥ Σ[ x ∈ fst (π'Gr (suc m) C.Cofiber) ]
        fst p (fst image (fst E x)) ≡ fst p ∣ Upper.coextension h q ∣₂ ∥₁
      take : (g : A →∙ A) → suspFun∙ (fst g) ≡ h ∘∙ mirror → Goal
      take g r = T.map (λ t → ∣ Lower.coextension g t ∣₂ , top h q g r t)
        (Iso.fun ST.PathIdTrunc₀Iso (reflects g (adjust h g r q)))
      step : (v : fst (π'Gr m A)) → fst (suspMapπ'Hom m) v ≡ ∣ h ∘∙ mirror ∣₂ → Goal
      step = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
        λ g t → T.rec T.squash₁ (take g) (Iso.fun ST.PathIdTrunc₀Iso (cong ∣_∣₂ (normalize m g) ∙ t))
