{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryMooreHopf where

-- A binary Moore space as the middle object of a Hopf-detected Toda bracket.
-- The auxiliary results on top cells, fibre lifts, and adjunction are
-- independent of any specific Hopf element.

open import Cubical.Foundations.Prelude hiding (lower; Lift)
open import Cubical.Foundations.Pointed hiding (id)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; ΩSuspAdjointIso; toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣ; bot□)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import LowMoore using (module Space)
open import LowMooreAdjoint using (S; s; up; down; double-natural; natural; up-zero; cancel; lower-null)
open import SevenFibreHopf using (module Adj)
open import SuspendedClasses using (normalize)
open import SuspendedCofiber using (module Additivity; module Factor; up∙-composition)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; contractible; weaken; sphere; pushout)
open import BinarySummand using (module Powers)
open import ThreeByThree using (Period)
open import TodaFibreReflection using (Reflects)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation
import Puppe
import SuspendedExtensionFactor as Extension
import TodaFibreReflection as Fibre
import TodaIndeterminacy as Orbit
import TodaSuspension as Suspension
open IsGroupHom

module Coefficient where

  -- For a Moore space with attaching degree two, the top map into a
  -- loop space with cyclic top coefficient has at most two possible
  -- classes. Keep the generator and its top restriction.

  module At (n : ℕ) (Y : Pointed₀) where
    module M = Space n 2
    module V = M.Into (Ω Y)
    private
      module L = Puppe.Loops Y
      Z = L.H M.M
      collapse = L.pull M.top
      start = Additivity.start (suc n) Y
      abstract
        two : (x : fst V.high) → pos 2 ℤ[ Z ]· fst collapse x ≡ ∣ const∙ _ _ ∣₂
        two x = sym (homPresℤ· collapse x (pos 2)) ∙ V.killed (pos 2 ℤ[ L.H (S₊∙ (suc (suc n))) ]· x)
          T.∣ x , sym (homPresℤ· start x (pos 2)) ∣₁

    module Mark (v : fst V.high)
      (spans : (x : fst V.high) → Σ[ k ∈ ℤ ] x ≡ k ℤ[ V.high ]· v) where
      axis = fst collapse v
      Cases : fst Z → Type₀
      Cases y = (y ≡ ∣ const∙ _ _ ∣₂) ⊎ (y ≡ axis)

      private
        abstract
          fold : (x : fst V.high) → Cases (fst collapse x)
          fold x = let k , e = spans x in subst Cases
            (sym (homPresℤ· collapse v k)
              ∙ cong (fst collapse) (homPresℤ· start v k ∙ sym e))
            (Powers.cases Z axis (two v) k)

      abstract
        read : (f : M.M →∙ Ω Y) → ∣ f ∘∙ M.bottom ∣₂ ≡ 1π' (suc n) →
          T.∥ Cases ∣ f ∣₂ ∥₁
        read f r = T.map (λ { (w , t) → subst Cases t (fold ∣ w ∣₂) })
          (Factor.through-top M.degree f r)

module Reflection where
  open import LowMooreAdjoint using (same)

  -- A test for a Toda bracket ending in a binary Moore space.
  -- If the top of β remains nonzero after two suspensions,
  -- precomposition by Σβ reflects zero into Ω of the top sphere.
  -- Every nonzero value is the double suspension of that same top.

  module At (n : ℕ) where
    t = suc n
    X = S₊∙ (suc (suc t))
    Y = S X
    Z = Ω Y
    private module C = Coefficient.At n Z
    module M = C.M
    private
      id = idfun∙ Y
      a : S₊∙ (suc t) →∙ Ω Z
      a = down {X = S₊∙ (suc t)} (down {X = X} id)
      v = ∣ a ∣₂
      R = Additivity.raise 2 t Y

      abstract
        mono : isMono R
        mono {x} {y} p = isoFunInjective (ST.setTruncIso ΩSuspAdjointIso) x y
          (isoFunInjective (ST.setTruncIso ΩSuspAdjointIso) (ST.map up x) (ST.map up y) p)

        degree : (x : fst C.V.high) → Σ[ k ∈ ℤ ] x ≡ k ℤ[ C.V.high ]· v
        degree x = let k , e = πₙ'Sⁿ-gen-by-idfun (suc (suc t)) (fst R x) in
          k , mono (e ∙ cong (k ℤ[ π'Gr (suc (suc t)) Y ]·_) (sym (cong ∣_∣₂ (same {X = S₊∙ (suc t)} id))) ∙ sym (homPresℤ· R v k))

        off : (f : S₊∙ t →∙ Ω Z) → ∣ f ∣₂ ≡ 1π' t
        off f = T.rec (ST.squash₂ _ _) (λ w → cong ∣_∣₂ (constantPointed≡ f (funExt w)))
          (sphere t (λ x → fst f x ≡ pt (Ω Z)) λ x →
            isConnectedPath (suc t) (isConnectedPath (suc (suc t))
              (isConnectedPath (suc (suc (suc t))) (sphereConnected (suc (suc (suc t)))) _ _) _ _) _ _)

      module Mark = C.Mark v degree

    module Test (r : ℕ) (β : S₊∙ (suc r) →∙ M.M) where
      module A = Adj X (suc r)
      top = ∣ s (s (M.top ∘∙ β)) ∣₂
      private
        abstract
          collapse : (k : S M.M →∙ Z) → ∣ down {X = M.M} k ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
            ∣ k ∣₂ ≡ ∣ const∙ _ _ ∣₂
          collapse k e = sym (cong ∣_∣₂ (cancel {X = M.M} k)) ∙ cong (ST.map up) e ∙ cong ∣_∣₂ up-zero

          eval : (k : S M.M →∙ Z) → ∣ down {X = M.M} k ∣₂ ≡ Mark.axis →
            fst A.up ∣ k ∘∙ s β ∣₂ ≡ top
          eval k e = cong ∣_∣₂ (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)
            ∙ cong up (cong (_∘∙ s β) (sym (cancel {X = M.M} k)) ∙ sym (natural (down {X = M.M} k) β)))
            ∙ cong (ST.map (λ w → up (up (w ∘∙ β)))) e
            ∙ cong ∣_∣₂ (cong (λ w → up (up w)) (∘∙-assoc a M.top β)
              ∙ double-natural a (M.top ∘∙ β) ∙ cong (_∘∙ s (s (M.top ∘∙ β))) (same {X = S₊∙ (suc t)} id)
              ∙ ∘∙-idʳ (s (s (M.top ∘∙ β))))

      abstract
        reflects : ¬ (top ≡ 1π' (suc (suc (suc r)))) → Reflects β Z
        reflects nz k p = T.rec (ST.squash₂ _ _) (Sum.rec (collapse k)
          (λ e → Empty.rec (nz (sym (eval k e) ∙ cong (fst A.up) p ∙ pres1 (snd A.up)))))
          (Mark.read (down {X = M.M} k) (off (down k ∘∙ M.bottom)))

        reads : (x : π' (suc (suc r)) Z) →
          T.∥ Σ[ k ∈ (S M.M →∙ Z) ] ∣ k ∘∙ s β ∣₂ ≡ x ∥₁ →
          ¬ (x ≡ 1π' (suc (suc r))) → fst A.up x ≡ top
        reads x m nz = T.rec (ST.squash₂ _ _) (λ { (k , p) →
          T.rec (ST.squash₂ _ _) (Sum.rec
            (λ e → Empty.rec (nz (sym p ∙ cong (ST.map (_∘∙ s β)) (collapse k e)
              ∙ cong ∣_∣₂ (constantPointed≡ _ refl))))
            (λ e → cong (fst A.up) (sym p) ∙ eval k e))
            (Mark.read (down {X = M.M} k) (off (down k ∘∙ M.bottom))) }) m

module Lift where

  -- Precomposing a lift with f detects the same left-null obstruction.
  -- It suffices that the fibre over the base point of the old lift be
  -- two degrees more connected than the dimension of the test domain.

  private
    unit : (n : ℕ) → Dimension ℓ-zero n Unit
    unit 0 = contractible (tt , λ _ → refl)
    unit (suc n) = weaken (unit n)

  abstract
    moore : (n m : ℕ) → Dimension ℓ-zero (suc (suc n)) (typ (Space.M n m))
    moore n m = pushout (suc n) (λ _ → tt) (fst (Space.degree n m)) (sphere (suc n))
      (unit (suc (suc n))) (weaken (sphere (suc n)))

  module Along {B C D E : Pointed₀} (h : D →∙ E) (i : C →∙ D)
    (p : h ∘∙ i ≡ const∙ C E) (f : B →∙ C) where
    module K = Fibre.Along h i p
    module F = π'LES K.inclusion
    private
      t : const∙ C E ∘∙ f ≡ const∙ B E
      t = ΣPathP (refl , sym (rUnit refl))

      q = sym (∘∙-assoc h i f) ∙ cong (_∘∙ f) p ∙ t

    module J = Fibre.Along h (i ∘∙ f) q
    private
      abstract
        same : (x : typ B) → fst K.inclusion (fst f x) ≡ fst J.inclusion x
        same x = cong (fst i (fst f x) ,_) (sym (
          cong-∙ ev (sym (∘∙-assoc h i f)) (cong (_∘∙ f) p ∙ t)
          ∙ sym (lUnit _) ∙ cong-∙ ev (cong (_∘∙ f) p) t ∙ sym (rUnit _)))
          where
          ev : (B →∙ E) → typ E
          ev u = fst u x

    abstract
      detect : {A : Pointed₀} (n : ℕ) → Dimension ℓ-zero n (typ A) →
        isConnected (suc (suc n)) (typ F.fib) → (g : A →∙ B) →
        ∣ J.inclusion ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ f ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂
      detect {A} n dim c g z = T.rec (ST.squash₂ _ _) (λ s →
        let v : typ A → typ F.fib
            v x = fst f (fst g x) , same (fst g x) ∙ cong (λ w → fst w x) s
        in T.rec (ST.squash₂ _ _) (λ e → cong ∣_∣₂
          (constantPointed≡ (f ∘∙ g) (funExt λ x → cong fst (e x))))
          (dim (λ x → v x ≡ pt F.fib) λ x → isConnectedPath (suc n) c _ _))
        (Iso.fun ST.PathIdTrunc₀Iso z)

module Transfer where

  -- Adjunction for a triple with an arbitrary middle space. The
  -- source is still a sphere, so the orientation and the action of
  -- the two indeterminacy terms use the usual homotopy group law.

  module On {a c : ℕ} {B : Pointed₀} (X : Pointed₀)
    (f : S₊∙ (suc c) →∙ Ω (S X)) (g : B →∙ S₊∙ (suc c)) (h : S₊∙ (suc a) →∙ B)
    (F : S₊∙ (suc (suc c)) →∙ S X) where
    private
      ε = up (idfun∙ (Ω (S X)))
      abstract
        evaluate : (n : ℕ) (u : S₊∙ (suc n) →∙ Ω (S X)) →
          ε ∘∙ s u ≡ botᵣ {A = X} (suc n) u
        evaluate n u = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl))

        adjoint : (n : ℕ) (x : fst (π'Gr n (Ω (S X)))) →
          fst (π'∘∙Hom (suc n) ε) (fst (suspMapπ'Hom n) x) ≡ fst (Adj.up X n) x
        adjoint n = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (cong (ε ∘∙_) (sym (normalize n u)) ∙ evaluate n u)

      module V = GroupStr (snd (π'Gr (suc (suc a)) (S X)))
      module R = Suspension.OnSphere f g h
      module N = Natural.Post ε (s f) (s g) (s h)
      module L = Variation.SameLeftClass (ε ∘∙ s f) F (s g) (s h)
      post = π'∘∙Hom (suc (suc a)) ε

    abstract
      send : ∣ botᵣ {A = X} (suc c) f ∣₂ ≡ ∣ F ∣₂ →
        (x : fst (π'Gr (suc a) (Ω (S X)))) → Toda.Bracket.Member f g h x →
        Toda.Bracket.Member F (s g) (s h) (V.inv (fst (Adj.up X (suc a)) x))
      send p x m = subst L.Target.Member
        (presinv (snd post) (fst R.E x) ∙ cong V.inv (adjoint (suc a) x))
        (L.member (cong ∣_∣₂ (evaluate c f) ∙ p) _ (N.member _ (R.member x m)))

  module Read {a : ℕ} {B C D : Pointed₀}
    (f : C →∙ D) (g : B →∙ C) (h : S₊∙ (suc a) →∙ B)
    {W : Group₀} (test : GroupHom (π'Gr (suc a) D) W) where
    module A = Orbit.For f g h
    private
      module V = GroupStr (snd (π'Gr (suc a) D))
      module R = GroupStr (snd W)
      abstract
        shift : (x : A.K.Classes) (u : A.Left) (v : A.Right) →
          A.shift x u v ≡ ∣ u ∘∙ s h ∣₂ V.· (x V.· ∣ f ∘∙ v ∣₂)
        shift = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → funExt λ _ → ST.squash₂ _ _ _ _))
          (λ _ _ _ → refl)

    abstract
      independent : ((u : A.Left) → isInKer test ∣ u ∘∙ s h ∣₂) →
        ((v : A.Right) → isInKer test ∣ f ∘∙ v ∣₂) →
        (x y : A.K.Classes) → A.K.Member x → A.K.Member y → fst test x ≡ fst test y
      independent l r x y m n = T.rec (R.is-set _ _) (λ { (u , v , t) → sym (
        cong (fst test) (sym t ∙ shift x u v) ∙ pres· (snd test) _ _
        ∙ cong₂ R._·_ (l u) (pres· (snd test) x _
          ∙ cong (fst test x R.·_) (r v) ∙ R.·IdR _)
        ∙ R.·IdL _) }) (A.contains m n)

-- For a bracket ⟨Ef,Eu,Eβ⟩ with u defined on a binary Moore space,
-- the nonvanishing of fu forces the Hopf invariant to be E²(qβ).
-- The proof separates reflection in the fibre from the two
-- indeterminacy terms in the suspended bracket.

open import ThreeByThree using (send)

module Along (n : ℕ) {b : ℕ} {X : Pointed₀}
  (f : S₊∙ (suc b) →∙ X) (h : Ω (S X) →∙ Reflection.At.Z n)
  (p : h ∘∙ toSuspPointed X ≡ const∙ _ _) where
  private module R = Reflection.At n
  module M = R.M
  module L = Lift.Along h (toSuspPointed X) p f
  F = suspMap b f
  i = toSuspPointed X ∘∙ f

  module At (r : ℕ) (u : M.M →∙ S₊∙ (suc b)) (β : S₊∙ (suc r) →∙ M.M) where
    module V = Toda.Bracket i u β
    module U = Toda.Bracket F (s u) (s β)
    module T₀ = R.Test r β
    module A = Adj X (suc r)
    D = π'Gr (suc (suc r)) (S X)
    G = π'Gr (suc (suc r)) R.Y
    read = π'∘∙Hom (suc r) h
    H = compGroupHom A.down (compGroupHom read T₀.A.up)
    private
      module J = GroupStr (snd D)
      module K = GroupStr (snd G)
      module P = Transfer.On X i u β F
      module I = Transfer.Read F (s u) (s β) H

      abstract
        lower : (x : U.Classes) → U.Member x → ∣ i ∘∙ u ∣₂ ≡ ∣ const∙ _ _ ∣₂
        lower x m = T.rec (ST.squash₂ _ _) (λ { ((a , _) , _) →
          cong ∣_∣₂ (cong (_∘∙ u) (sym (Iso.ret ΩSuspAdjointIso i)))
            ∙ lower-null (up i) u (cong ∣_∣₂ (cong (_∘∙ s u) mark ∙ a)) }) m
          where
          mark : up i ≡ F
          mark = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x j) → refl }) , refl)

        left : isProp (π' (suc (suc (suc n))) (S X)) → Period 2 G T₀.top →
          (w : I.A.Left) → Period 2 D ∣ w ∘∙ s (s β) ∣₂
        left gap two w = T.rec (ST.squash₂ _ _) (λ { (v , t) → subst (Period 2 D)
          (cong ∣_∣₂ (cong (v ∘∙_) (up∙-composition 2 M.top β)
            ∙ sym (∘∙-assoc v (s (s M.top)) (s (s β))))
            ∙ cong (ST.map (_∘∙ s (s β))) t)
          (send {n = 2} (π'∘∙Hom (suc (suc r)) v) T₀.top two) })
          (Extension.At.factor M.degree 1 w (gap _ _))

        raised : Period 2 G T₀.top → (x : V.Classes) →
          fst T₀.A.up (fst read x) ≡ T₀.top → fst H (J.inv (fst A.up x)) ≡ T₀.top
        raised two x e = presinv (snd H) (fst A.up x)
          ∙ cong K.inv (cong (λ y → fst T₀.A.up (fst read y)) (Iso.ret (fst A.adj) x) ∙ e)
          ∙ sym (GroupTheory.invUniqueL G {g = T₀.top} {h = T₀.top}
            (cong (T₀.top K.·_) (sym (K.·IdR T₀.top)) ∙ two))

    module Proof (c : isConnected (suc (suc (suc (suc n)))) (typ L.F.fib))
      (nz : ¬ (∣ f ∘∙ u ∣₂ ≡ ∣ const∙ _ _ ∣₂))
      (live : ¬ (T₀.top ≡ 1π' (suc (suc (suc r))))) where
      private
        module N = L.J.Test u β (T₀.reflects live)

      abstract
        loops : (x : V.Classes) → V.Member x → fst T₀.A.up (fst read x) ≡ T₀.top
        loops x m = T₀.reads (fst read x) (N.factor x m) λ z →
          nz (L.detect (suc (suc n)) (Lift.moore n 2) c u (N.reflect x m z))

        reads : ∣ u ∘∙ β ∣₂ ≡ 1π' (suc r) →
          isProp (π' (suc (suc (suc n))) (S X)) → Period 2 G T₀.top →
          ((x : fst D) → Period 2 D x → isInKer H x) →
          ((v : I.A.Right) → isInKer H ∣ F ∘∙ v ∣₂) →
          (y : U.Classes) → U.Member y → fst H y ≡ T₀.top
        reads null gap two kills right y m = T.rec (ST.squash₂ _ _) (λ { (x , t) →
          I.independent (λ w → kills _ (left gap two w)) right y (J.inv (fst A.up x)) m
            (P.send (cong ∣_∣₂ (sym (bot□ b f))) x t)
            ∙ raised two x (loops x t) }) (V.from-null-classes (lower y m) null)
