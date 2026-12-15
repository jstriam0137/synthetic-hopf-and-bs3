{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module Toda where

-- Triple Toda brackets of pointed maps. Keep the two nullhomotopies
-- explicit until passing to the homotopy class of the composite.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; lUnit; rCancel; assoc)
open import Cubical.Foundations.Isomorphism using (Iso; compIso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; ΩSuspAdjointIso)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (ΩfunExtIso)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (cofiber-extension∙)
open import StemSeven.CellCollapse using (collapse)
import StemSeven.EtaPre as Pre

-- Two nullhomotopies differ by a loop at the constant map. Via the
-- suspension adjunction its component belongs to the next homotopy group.
abstract
  same-null : (n : ℕ) {B : Pointed₀} → isContr (π' (suc (suc n)) B)
    → {f : S₊∙ (suc n) →∙ B} (p q : f ≡ const∙ _ _) → PT.∥ p ≡ q ∥₁
  same-null n {B} vanish p q = PT.map cancel (Iso.fun ST.PathIdTrunc₀Iso diff)
    where
    e : Iso (const∙ (S₊∙ (suc n)) B ≡ const∙ _ _) (S₊∙ (suc (suc n)) →∙ B)
    e = compIso (ΩfunExtIso (S₊∙ (suc n)) B) (ΩSuspAdjointIso {A = S₊∙ (suc n)} {B = B})
    diff : ST.∣ Iso.fun e (sym p ∙ q) ∣₂ ≡ ST.∣ Iso.fun e refl ∣₂
    diff = isContr→isProp vanish _ _
    cancel : Iso.fun e (sym p ∙ q) ≡ Iso.fun e refl → p ≡ q
    cancel t = rUnit p ∙ cong (p ∙_) (sym loop) ∙ assoc p (sym p) q
      ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)
      where
      loop : sym p ∙ q ≡ refl
      loop = sym (Iso.ret e _) ∙ cong (Iso.inv e) t ∙ Iso.ret e refl

module Triple {m n : ℕ} {B D : Pointed₀} (f : B →∙ D)
  (g : S₊∙ (suc n) →∙ B) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  private
    X = S₊∙ (suc m)
    Y = S₊∙ (suc n)

  C = P.cofib∙ (fst g)
  Left = f ∘∙ g ≡ const∙ Y D
  Right = g ∘∙ h ≡ const∙ X B

  extension : Left → C →∙ D
  extension p = cofiber-extension∙ (fst g) (pt D) (fst f) (λ a → sym (cong (λ u → fst u a) p))

  coextension : Right → S₊∙ (suc (suc m)) →∙ C
  fst (coextension q) north = P.inl tt
  fst (coextension q) south = P.inr (pt B)
  fst (coextension q) (merid x i) = (P.push (fst h x)
    ∙ cong (P.inr {f = λ (_ : typ Y) → tt} {g = fst g}) (cong (λ u → fst u x) q)) i
  snd (coextension q) = refl

  projection : C →∙ S₊∙ (suc (suc n))
  projection = collapse , refl

  restrict : (p : Left) (x : typ B) → fst (extension p) (P.inr x) ≡ fst f x
  restrict p x = refl

  abstract
    lift : (q : Right) → projection ∘∙ coextension q ≡ suspMap m h
    lift q = ΣPathP (funExt eq , sym (rUnit refl)) ∙ Pre.With.to-normal h
      where
      eq : (x : S₊ (suc (suc m))) → collapse (fst (coextension q) x) ≡ suspFun (fst h) x
      eq north = refl
      eq south = refl
      eq (merid x i) j = (cong-∙ (fst projection) (P.push (fst h x))
        (cong (P.inr {f = λ (_ : typ Y) → tt} {g = fst g}) (cong (λ u → fst u x) q))
        ∙ sym (rUnit (merid (fst h x)))) j i

  Target = π' (suc (suc m)) D

  value : Left → Right → Target
  value p q = ST.∣ extension p ∘∙ coextension q ∣₂

  InBracket : Target → Type₀
  InBracket x = PT.∥ Σ[ p ∈ Left ] Σ[ q ∈ Right ] value p q ≡ x ∥₁

  module Unique (left-zero : isContr (π' (suc (suc n)) D))
    (right-zero : isContr (π' (suc (suc m)) B)) where
    abstract
      independent : (p p' : Left) (q q' : Right) → value p q ≡ value p' q'
      independent p p' q q' = PT.rec2 (ST.squash₂ _ _) (λ a b → cong₂ value a b)
        (same-null n left-zero p p') (same-null m right-zero q q')

    module Defined (fg : ST.∣ f ∘∙ g ∣₂ ≡ 1π' (suc n))
      (gh : ST.∣ g ∘∙ h ∣₂ ≡ 1π' (suc m)) where
      choices : PT.∥ Left × Right ∥₁
      choices = PT.map2 _,_ (Iso.fun ST.PathIdTrunc₀Iso fg) (Iso.fun ST.PathIdTrunc₀Iso gh)

      private
        read : PT.∥ Left × Right ∥₁ → Target
        read = PT.rec→Set ST.squash₂ (λ z → value (fst z) (snd z))
          (λ a b → independent (fst a) (fst b) (snd a) (snd b))

      bracket : Target
      bracket = read choices

      abstract
        computes : (p : Left) (q : Right) → bracket ≡ value p q
        computes p q = cong read (PT.squash₁ choices PT.∣ p , q ∣₁)

        member : InBracket bracket
        member = PT.rec PT.squash₁
          (λ { (p , q) → PT.∣ p , q , sym (computes p q) ∣₁ }) choices

        unique : (x : Target) → InBracket x → bracket ≡ x
        unique x = PT.rec (ST.squash₂ _ _) λ { (p , q , e) → computes p q ∙ e }

module Order where
  -- A scalar annihilating the middle map of a Toda bracket also kills
  -- the bracket when the final map desuspends and the two groups
  -- contributing to its indeterminacy vanish. Move the degree map
  -- through the final map, then factor the bracket through ΣY.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (north; south; merid; suspFunIdFun)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
  import StemSeven.EtaPre as Pre

  private
    Iₛ : (n : ℕ) → S₊∙ (suc n) →∙ S₊∙ (suc n)
    Iₛ n = idfun∙ _

    degree : (k n : ℕ) → S₊∙ (suc n) →∙ S₊∙ (suc n)
    degree k n = pinchMultiple k (Iₛ n)

    abstract
      suspended : (k m : ℕ) → ∣ Pre.With.straight (degree k m) ∣₂ ≡
        pos k ℤ[ π'Gr (suc m) (S₊∙ (suc (suc m))) ]· ∣ Iₛ (suc m) ∣₂
      suspended k m = cong ∣_∣₂ (Pre.With.to-normal (degree k m))
        ∙ cong (fst hom) (sym (pinchMultiple-class m k (Iₛ m)))
        ∙ homPresℤ· hom ∣ Iₛ m ∣₂ (pos k)
        ∙ cong (pos k ℤ[ π'Gr (suc m) (S₊∙ (suc (suc m))) ]·_)
          (cong ∣_∣₂ (sym (Pre.With.to-normal (Iₛ m)) ∙ ΣPathP (suspFunIdFun , refl)))
        where
        hom : GroupHom (π'Gr m (S₊∙ (suc m))) (π'Gr (suc m) (S₊∙ (suc (suc m))))
        hom = suspMapπ'Hom {A = S₊∙ (suc m)} m

      scale : {B : Pointed₀} (k m : ℕ) (u : S₊∙ (suc m) →∙ B)
        (d : S₊∙ (suc m) →∙ S₊∙ (suc m))
        → ∣ d ∣₂ ≡ pos k ℤ[ π'Gr m (S₊∙ (suc m)) ]· ∣ Iₛ m ∣₂
        → ∣ u ∘∙ d ∣₂ ≡ pos k ℤ[ π'Gr m B ]· ∣ u ∣₂
      scale {B} k m u d mark = cong (fst (π'∘∙Hom m u)) mark
        ∙ homPresℤ· (π'∘∙Hom m u) ∣ Iₛ m ∣₂ (pos k)
        ∙ cong (pos k ℤ[ π'Gr m B ]·_) (cong ∣_∣₂ (∘∙-idˡ u))

      multiple : {B : Pointed₀} (k m : ℕ) (u : S₊∙ (suc m) →∙ B)
        → ∣ u ∘∙ degree k m ∣₂ ≡ pos k ℤ[ π'Gr m B ]· ∣ u ∣₂
      multiple k m u = scale k m u (degree k m) (sym (pinchMultiple-class m k (Iₛ m)))

      move : (k m n : ℕ) (β : S₊∙ (suc m) →∙ S₊∙ (suc n)) →
        ∣ suspMap m β ∘∙ degree k (suc m) ∣₂ ≡ ∣ degree k (suc n) ∘∙ suspMap m β ∣₂
      move k m n β = multiple k (suc m) (suspMap m β)
        ∙ cong (pos k ℤ[ π'Gr (suc m) (S₊∙ (suc (suc n))) ]·_) (cong ∣_∣₂ (sym (∘∙-idʳ (suspMap m β))))
        ∙ sym (homPresℤ· (Pre.With.At.by β (S₊∙ (suc (suc n)))) ∣ Iₛ (suc n) ∣₂ (pos k))
        ∙ cong (fst (Pre.With.At.by β (S₊∙ (suc (suc n))))) (pinchMultiple-class (suc n) k (Iₛ (suc n)))

  module Naturality {m n l : ℕ} {B D : Pointed₀} (f : B →∙ D)
    (g : S₊∙ (suc n) →∙ B) (h : S₊∙ (suc m) →∙ S₊∙ (suc n))
    (a : S₊∙ (suc l) →∙ S₊∙ (suc m)) where
    private
      module T = Triple f g h
      module U = Triple f g (h ∘∙ a)

    -- Keep the underlying homotopy pointwise and fill only the basepoint.
    pre-null : T.Right → U.Right
    pre-null q i .fst x = fst (q i) (fst a x)
    pre-null q i .snd = hcomp (λ j → λ
      { (i = i0) → snd (∘∙-assoc g h a j)
      ; (i = i1) → rUnit refl (~ j) }) (snd (q i ∘∙ a))

    abstract
      pre : (p : T.Left) (q : T.Right) →
        U.value p (pre-null q) ≡ ∣ (T.extension p ∘∙ T.coextension q) ∘∙ Pre.With.straight a ∣₂
      pre p q = cong ∣_∣₂ (cong (T.extension p ∘∙_) eq
        ∙ sym (∘∙-assoc (T.extension p) (T.coextension q) (Pre.With.straight a)))
        where
        eq : U.coextension (pre-null q) ≡ T.coextension q ∘∙ Pre.With.straight a
        eq = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , rUnit refl)

  module Scalar {B D : Pointed₀} (m n : ℕ) (f : B →∙ D)
    (g : S₊∙ (suc n) →∙ B) (h : S₊∙ (suc m) →∙ S₊∙ (suc n))
    (left-zero : isContr (π' (suc (suc n)) D))
    (right-zero : isContr (π' (suc (suc m)) B)) where
    private
      module T = Triple f g h
      module V = Triple {m = m} f g
      X = S₊∙ (suc m)
      Y = S₊∙ (suc n)

      -- Homotopic last maps give identical values even when the two
      -- nullhomotopies of the adjacent composite were chosen independently.
      change : (u v : X →∙ Y) → u ≡ v → (p : T.Left) (q : V.Right u) (r : V.Right v) →
        V.value u p q ≡ V.value v p r
      change u v e p q = J (λ w _ → (r : V.Right w) → V.value u p q ≡ V.value w p r)
        (λ r → PT.rec (ST.squash₂ _ _) (cong (V.value u p)) (same-null m right-zero q r)) e

    module At (k : ℕ) where
      private
        u = h ∘∙ degree k m
        v = degree k n ∘∙ h
        module A = Naturality f g h (degree k m)
        module C = Naturality f g (degree k n) h
        module L = Triple f g (degree k n)

        -- After moving k, choose the nullhomotopy of g ∘ k and
        -- precompose by h. The resulting bracket factors through ΣY.
        factor : (p : T.Left) (r : L.Right) → V.value v p (C.pre-null r) ≡ 1π' (suc (suc m))
        factor p r = C.pre p r
          ∙ cong (ST.map (_∘∙ Pre.With.straight h))
              (isContr→isProp left-zero (L.value p r) (1π' (suc (suc n))))
          ∙ cong ∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))

      abstract
        annihilate : ∣ u ∣₂ ≡ ∣ v ∣₂ →
          pos k ℤ[ π'Gr n B ]· ∣ g ∣₂ ≡ 1π' (suc n) → (p : T.Left) (q : T.Right) →
          pos k ℤ[ π'Gr (suc m) D ]· T.value p q ≡ 1π' (suc (suc m))
        annihilate commutes killed p q = PT.rec2 (ST.squash₂ _ _)
          (λ e r → sym (scale k (suc m) (T.extension p ∘∙ T.coextension q)
            (Pre.With.straight (degree k m)) (suspended k m))
            ∙ sym (A.pre p q) ∙ change u v e p (A.pre-null q) (C.pre-null r) ∙ factor p r)
          (Iso.fun ST.PathIdTrunc₀Iso commutes)
          (Iso.fun ST.PathIdTrunc₀Iso (multiple k n g ∙ killed))

  -- Freudenthal supplies the desuspension in the dimensions of ⟨ν, η, ν⟩.
  abstract
    twice : (f : S₊∙ 13 →∙ S₊∙ 10) (g : S₊∙ 14 →∙ S₊∙ 13) (h : S₊∙ 17 →∙ S₊∙ 14)
      → isContr (π' 15 (S₊∙ 10)) → isContr (π' 18 (S₊∙ 13))
      → pos 2 ℤ[ π'Gr 13 (S₊∙ 13) ]· ∣ g ∣₂ ≡ 1π' 14
      → (p : Triple.Left f g h) (q : Triple.Right f g h)
      → pos 2 ℤ[ π'Gr 17 (S₊∙ 10) ]· Triple.value f g h p q ≡ 1π' 18
    twice f g h left-zero right-zero = Scalar.At.annihilate 16 13 f g h left-zero right-zero 2 commutes
      where
      commutes : ∣ h ∘∙ degree 2 16 ∣₂ ≡ ∣ degree 2 13 ∘∙ h ∣₂
      commutes = PT.rec (ST.squash₂ _ _)
        (λ { (β , e) → subst (λ u → ∣ u ∘∙ degree 2 16 ∣₂ ≡ ∣ degree 2 13 ∘∙ u ∣₂)
          e (move 2 15 12 β) })
        (isConnectedSuc→isSurjection {n = 9} (isConnectedSuspMap 15 12) h)
