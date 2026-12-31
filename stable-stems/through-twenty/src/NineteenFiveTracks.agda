{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenFiveTracks where

-- For 8v on S⁷, compare right tracks after postcomposition with
-- η₆. The nullity of 2η₆ supplies an origin because its ambiguity
-- is killed when pulled back along the fourth multiple of v.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T

private module SuspendedSelection where
  -- A detector on the desuspended right nullhomotopy suffices to
  -- select one bracket value. Only its kernel needs to be killed
  -- after suspension and postcomposition with the first entry.
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.HITs.Sn using (S₊∙)
  open ST using (∣_∣₂; ∥_∥₂)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import HigherStems.TodaNullVariation using (module Adjunct)
  import DiagonalNull
  import NullComponents as N
  import TodaSelection as Toda
  open IsGroupHom

  module For {m : ℕ} {B C D Y : Pointed₀}
    (a : Cubical.HITs.Susp.Susp∙ (typ C) →∙ D)
    (f : B →∙ C) (g : S₊∙ (suc m) →∙ B) (h : C →∙ Y) where
    module P = Toda.Selected.For a (suspFun∙ (fst f)) (suspFun∙ (fst g))
    G = π'Gr (suc m) C
    E = suspMapπ'Hom {A = C} (suc m)
    post = π'∘∙Hom (suc m) h

    module With {r : ℕ} (finite : isFinSet (fst G))
      (labels : π' (suc (suc m)) Y ≃ Fin r)
      (exists : T.∥ N.Null (f ∘∙ g) ∥₁)
      (origin : ∥ N.Null (h ∘∙ (f ∘∙ g)) ∥₂)
      (vanish : (x : fst G) → isInKer post x → isInKer P.post (fst E x)) where
      private
        module L = N.Select h (f ∘∙ g) finite labels exists origin
        module R = P.With (λ (i : L.Selected) → DiagonalNull.lift f g (fst i))
        module Tgt = GroupStr (snd (π'Gr (suc (suc m)) D))
        module A = Adjunct (S₊∙ (suc m)) C
        abstract
          right : R.Right
          right i j = cong (fst P.post) (cong ∣_∣₂ (DiagonalNull.Pair.difference f g (fst i) (fst j)))
            ∙ presinv (snd P.post) ∣ suspMap (suc m) (A.map (sym (fst i) ∙ fst j)) ∣₂
            ∙ cong Tgt.inv (vanish ∣ A.map (sym (fst i) ∙ fst j) ∣₂ (L.kernel i j))
            ∙ GroupTheory.inv1g (π'Gr (suc (suc m)) D)

      abstract
        choose : P.Left → T.∥ P.LeftNull ∥₁ → P.Candidate
        choose off p = R.choose off right p L.attained

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
open import HigherStems.SuspendedDegree using (suspended-degree-class)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (S)
import StemSeven.EtaPre as Pre
import TodaSelection as Toda
import NullComponents as N

import HigherStems.Toda as Br
import TodaCongruence as C
open ST using (∣_∣₂; ∥_∥₂)
open IsGroupHom

B = π'Gr 21 (S 6)
E = suspMapπ'Hom {A = S 6} 21
E' = suspMapπ'Hom {A = S 6} 22
G = π'Gr 22 (S 7)
P = π'Gr 7 (S 4)
U = S 7 →∙ S 4
V = S 21 →∙ S 6
private
  α = degree 6 2
  β = degree 6 4
  d = α ∘∙ β
  H = π'Gr 7 (S 7)
  i = idfun∙ (S 7)
  module A = Toda.Degree.Action 21 6
  abstract
    mark : ∣ suspFun∙ (fst d) ∣₂ ≡ ∣ degree 7 8 ∣₂
    mark = cong ∣_∣₂ (Pre.With.to-normal d)
      ∙ sym (Toda.Degree.Action.post 6 6 2 β)
      ∙ cong (pos 2 ℤ[ H ]·_) (suspended-degree-class 6 4 ∙ sym (pinchMultiple-class 7 4 i))
      ∙ sym (multiply H ∣ i ∣₂ 2 4) ∙ pinchMultiple-class 7 8 i

    first : (u : U) → Period 8 P ∣ u ∣₂ → T.∥ N.Null (u ∘∙ suspFun∙ (fst d)) ∥₁
    first u t = Iso.fun ST.PathIdTrunc₀Iso
      (cong (fst (π'∘∙Hom 7 u)) mark ∙ source-degree 7 8 u ∙ t)

    last : isInjective E → (v : V) → Period 8 B ∣ v ∣₂ → T.∥ N.Null (d ∘∙ v) ∥₁
    last mono v p = Iso.fun ST.PathIdTrunc₀Iso (mono ∣ d ∘∙ v ∣₂
      (cong (fst E) (cong ∣_∣₂ (∘∙-assoc α β v))
        ∙ sym (A.post 2 (β ∘∙ v)) ∙ cong (pos 2 ℤ[ G ]·_) (sym (A.post 4 v))
        ∙ sym (multiply G (fst E ∣ v ∣₂) 2 4) ∙ send {n = 8} E ∣ v ∣₂ p))

module By (η : S 6 →∙ S 5)
    (period : Period 2 (π'Gr 6 (S 5)) ∣ η ∣₂)
    (four : (x : π' 8 (S 5)) → Period 4 (π'Gr 7 (S 5)) x) where
  private
    abstract
      base : T.∥ N.Null (η ∘∙ α) ∥₁
      base = Iso.fun ST.PathIdTrunc₀Iso (source-degree 6 2 η ∙ period)

    module Right (v : V) where
      w = β ∘∙ v
      abstract
        off : (x : S 7 →∙ S 5) → ∣ x ∘∙ suspFun∙ (fst w) ∣₂ ≡ 1π' 23
        off x =
          let t = π'∘∙Hom 22 x in
          cong ∣_∣₂ (cong (x ∘∙_) (Pre.With.to-normal w))
          ∙ cong (fst t) (sym (A.post 4 v))
          ∙ homPresℤ· t (fst E ∣ v ∣₂) (pos 4)
          ∙ send {n = 4} (Pre.With.At.by v (S 5)) ∣ x ∣₂ (four ∣ x ∣₂)

        origin : ∥ N.Null (η ∘∙ (d ∘∙ v)) ∥₂
        origin = ST.map ((cong (η ∘∙_) (∘∙-assoc α β v) ∙ sym (∘∙-assoc η α w)) ∙_)
          (N.Pull.With.component (η ∘∙ α) w off base)

  module With {r : ℕ} (mono : isInjective E)
    (finite : isFinSet (π' 23 (S 6))) (labels : π' 23 (S 5) ≃ Fin r)
    (left : (u : S 8 →∙ S 4) (x : π' 24 (S 8)) → isInKer (π'∘∙Hom 23 u) x)
    (right : (u : U) (x : π' 23 (S 6)) → isInKer (π'∘∙Hom 22 η) x →
      isInKer (π'∘∙Hom 23 u) (fst E' x)) where
    module At (u : U) (v : V) (p : Period 8 P ∣ u ∣₂) (q : Period 8 B ∣ v ∣₂) where
      private
        module R = SuspendedSelection.For.With u d v η finite labels (last mono v q)
          (Right.origin v) (right u)
      private
        picked = R.choose (λ z → left z ∣ suspFun∙ (fst (suspFun∙ (fst v))) ∣₂) (first u p)

      abstract
        selected : Br.Bracket.Candidate u (degree 7 8) (suspMap 21 v)
        selected = fst picked , C.At.respects u u (suspFun∙ (fst d)) (degree 7 8)
          (suspFun∙ (fst v)) (suspMap 21 v) refl mark (cong ∣_∣₂ (Pre.With.to-normal v))
          (fst picked) (snd picked)
