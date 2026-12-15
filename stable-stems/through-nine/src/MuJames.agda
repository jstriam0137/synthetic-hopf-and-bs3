{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuJames where

-- The boundary of a map on a cofiber with a specified lift on the bottom.
-- A lift after precomposing the collapse factor forces the corresponding
-- attaching map into the fibre to be null.
open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; rCancel; cong-∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import LowMooreAdjoint using (S; s; up; down)
import LowMoore

private
  solve : {X : Type₀} {a b c : X} {p : a ≡ b} (r : b ≡ c) {q : a ≡ c} →
    p ∙ r ≡ q → p ≡ q ∙ sym r
  solve {p = p} r h = rUnit p ∙ cong (p ∙_) (sym (rCancel r)) ∙ assoc p r (sym r)
    ∙ cong (_∙ sym r) h

  cancel : {X : Type₀} {a b c : X} {p q : a ≡ b} (r : b ≡ c) → p ∙ r ≡ q ∙ r → p ≡ q
  cancel {q = q} r h = solve r h ∙ sym (solve {p = q} r refl)

module Factor {A B D X : Pointed₀} (h : A →∙ Ω B)
  (j : D →∙ π'LES.fib h) (t : X →∙ D) (f : PointedArrow.Cofiber t →∙ A)
  (e : (d : typ D) → fst f (inr d) ≡ fst (fst j d)) where

  module F = π'LES h
  private
    g = fst h
    o = fst f (inl tt)
    v : (d : typ D) → g (fst f (inr d)) ≡ pt (Ω B)
    v d = cong g (e d) ∙ snd (fst j d)
    edge : (x : typ X) → o ≡ fst f (inr (fst t x))
    edge x = cong (fst f) (push x)

  a : S X →∙ Ω B
  fst a north = g o
  fst a south = pt (Ω B)
  fst a (merid x i) = (cong g (edge x) ∙ v (fst t x)) i
  snd a = cong g (snd f) ∙ snd h

  abstract
    factors : h ∘∙ f ≡ a ∘∙ connecting∙ (fst t)
    factors = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ
      { (inl tt) → refl
      ; (inr d) → v d
      ; (push x i) → λ k → compPath-filler (cong g (edge x)) (v (fst t x)) k i })

  private
    carry : {x y : typ A} (r : x ≡ y) (l : g y ≡ pt (Ω B)) →
      Path (typ F.fib) (x , cong g r ∙ l) (y , l)
    carry r l i = r i , compPath-filler' (cong g r) l (~ i)

  module Lift {W : Pointed₀} (b : W →∙ X) (w : S W →∙ A) (p : a ∘∙ s b ≡ h ∘∙ w) where
    private
      u = j ∘∙ (t ∘∙ b)
      N = snd f ∙ sym (snd w)
      mer : (x : typ W) → fst w north ≡ fst w south
      mer x = cong (fst w) (merid x)
      P = cong (λ z → fst z north) p
      Q = cong (λ z → fst z south) p

      abstract
        north-edge : P ≡ cong g N
        north-edge = solve (cong g (snd w)) (cancel (snd h)
          (sym (assoc P (cong g (snd w)) (snd h))
          ∙ Square→compPath (λ i k → snd (p i) k)
          ∙ sym (rUnit (refl ∙ snd a))
          ∙ sym (lUnit (snd a)))) ∙ sym (cong-∙ g (snd f) (sym (snd w)))
          where
          open import Cubical.Foundations.GroupoidLaws using (lUnit)

        across : (x : typ W) → cong g (edge (fst b x)) ∙ v (fst t (fst b x))
          ≡ cong g N ∙ cong g (mer x) ∙ sym Q
        across x = solve Q (sym (Square→compPath (λ i k → fst (p i) (merid x k))))
          ∙ cong (λ z → (z ∙ cong g (mer x)) ∙ sym Q) north-edge
          ∙ sym (assoc _ _ _)

        path : (x : typ W) → Path (typ F.fib) (fst u x) (fst w south , sym Q)
        path x = sym (carry (edge (fst b x)) (v d) ∙ carry (e d) (snd (fst j d)))
          ∙ cong (o ,_) (across x) ∙ carry N (cong g (mer x) ∙ sym Q) ∙ carry (mer x) (sym Q)
          where
          d : typ D
          d = fst t (fst b x)

    abstract
      null : j ∘∙ (t ∘∙ b) ≡ const∙ W F.fib
      null = constantPointed≡ u (funExt λ x → path x ∙ sym (path (pt W)) ∙ snd u)

  abstract
    kernel : (b : S₊∙ 6 →∙ X) → isInIm (F.A→B 6) ∣ a ∘∙ s b ∣₂ →
      ∣ j ∘∙ (t ∘∙ b) ∣₂ ≡ 1π' 6
    kernel b = T.rec (ST.squash₂ _ _) (λ { (v , e) → lift-v v e })
      where
      lift-v : (v : fst (π'Gr 6 A)) → fst (F.A→B 6) v ≡ ∣ a ∘∙ s b ∣₂ →
        ∣ j ∘∙ (t ∘∙ b) ∣₂ ≡ 1π' 6
      lift-v = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → ST.squash₂ _ _ _ _))
        λ w e → T.rec (ST.squash₂ _ _) (λ p → cong ∣_∣₂ (Lift.null b w (sym p)))
          (Iso.fun ST.PathIdTrunc₀Iso e)

private
  module D = LowMoore.Space 5 2
  module M = LowMoore.Space 4 8
  A = Ω (S₊∙ 3)
  B = Ω (S₊∙ 5)
  U = π'Gr 6 B
  η = suspMap 2 HopfMap
  adjoint-η : down η ≡ toSuspPointed (S₊∙ 2) ∘∙ HopfMap
  adjoint-η = cong down a ∙ Iso.ret ΩSuspAdjointIso _
    where
    open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
    a : η ≡ up (toSuspPointed (S₊∙ 2) ∘∙ HopfMap)
    a = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

module On (h : A →∙ B) (j : S₊∙ 2 →∙ π'LES.fib h)
  (bottom : (x : typ (S₊∙ 2)) → fst (fst j x) ≡ fst (toSuspPointed (S₊∙ 2)) x)
  (t : S M.M →∙ S₊∙ 3) (f : PointedArrow.Cofiber t →∙ A)
  (restrict : f ∘∙ PointedArrow.quotient t ≡ down η) where
  private
    module F = π'LES h
    Z = π'Gr 5 F.fib
    g = j ∘∙ HopfMap
    b = s M.bottom
    equation : (d : typ (S₊∙ 3)) → fst f (inr d) ≡ fst (fst g d)
    equation d = cong (λ z → fst z d) (restrict ∙ adjoint-η)
      ∙ sym (bottom (fst HopfMap d))
    module C = Factor h g t f equation
  open C public using (a; factors)
  α : fst U
  α = ∣ a ∘∙ s b ∣₂

  x = ∣ HopfMap ∘∙ (t ∘∙ b) ∣₂

  private
    abstract
      twice : ∣ a ∘∙ s (b ∘∙ D.degree) ∣₂ ≡ pos 2 ℤ[ U ]· α
      twice = cong ∣_∣₂ (cong (a ∘∙_) r ∙ sym (∘∙-assoc a (s b) (s D.degree)))
        ∙ D.Into.times B α
        where
        r : s (b ∘∙ D.degree) ≡ s b ∘∙ s D.degree
        r = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , rUnit refl)

      below : ∣ g ∘∙ (t ∘∙ (b ∘∙ D.degree)) ∣₂ ≡ pos 2 ℤ[ Z ]· fst (π'∘∙Hom 5 j) x
      below = cong ∣_∣₂ (cong (g ∘∙_) (sym (∘∙-assoc t b D.degree))
        ∙ sym (∘∙-assoc g (t ∘∙ b) D.degree)
        ∙ cong (_∘∙ D.degree) (∘∙-assoc j HopfMap (t ∘∙ b)))
        ∙ D.Into.action F.fib (j ∘∙ (HopfMap ∘∙ (t ∘∙ b)))

  abstract
    obstruction : isInIm (F.A→B 6) (pos 2 ℤ[ U ]· α) →
      pos 2 ℤ[ Z ]· fst (π'∘∙Hom 5 j) x ≡ 1π' 6
    obstruction e = sym below ∙ C.kernel (b ∘∙ D.degree) (subst (isInIm (F.A→B 6)) (sym twice) e)
