{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangScalar where

-- A transparent traversal of the marked Chang system. Its middle
-- projection is independent of both free fillings on the first
-- letter. The auxiliary β and the degree-two map disappear.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.SixthRange using (module At)
open import StableStems.Vanishing using (fourth-stem)
open import HigherStems.TodaNullVariation using (module Adjunct)
open import LowProducts using (η; ν; ν²·η)
open import MuProduct using (module Right)
open import SuspendedClasses using (pointed)
open import MooreEtaCell using (Y; Target)
open import MooreMiddleCell using (collapse; middle)
open import ChangLetters using (module Four; α-mid; β; β-mid)
open import ChangDegrees using (D; U)
open import ChangRows using (r; s; first)
open import TriangularCollapse using (represented; from-set)
import ChangSource
import ChangDegrees
import ChangRows
import ChangValue
import TriangularCollapse as TC
import StemSeven.EtaPre as Pre
open IsGroupHom

Z = S₊∙ 13
G = π'Gr 19 Z
P = S₊∙ 16 →∙ Z
module A = GroupStr (snd Four.B)
letter = A.inv (pos 6 ℤ[ Four.B ]· ∣ ν 8 ∣₂)
module Scalar (a : P) = TC.Scalar {z = pt Z} (fst a) D (η 13) r (η 14) (η 15)

private
  conn = isConnectedSubtr 3 11 (sphereConnected 13)
  module Left = TC.Free {Z = Z} (idfun∙ (S₊∙ 16)) conn (λ _ → isContr→isProp (fourth-stem 7) _ _)
  V = π'Gr 18 Z
  u = Right.by-η Z 16

  abstract
    zero : (x : fst V) → isInKer u x
    zero x = T.rec (ST.squash₂ _ _) (Sum.rec
      (λ p → cong (fst u) p ∙ pres1 (snd u))
      (λ p → cong (fst u) p ∙ ν²·η 4)) (At.two-classes 5 x)

  module Last = TC.Free {Z = Z} (η 15) conn
    (λ f → cong ∣_∣₂ (cong (f ∘∙_) (Pre.With.to-normal (η 15))) ∙ zero ∣ f ∣₂)

value : (a : P) → Scalar.Left a → Scalar.Diagonal a → fst G
value a l q = ST.rec ST.squash₂ (λ e → ∣ Scalar.value a l e q ∣₂) first

abstract
  same : (a : P) (l l' : Scalar.Left a) (q q' : Scalar.Diagonal a) →
    value a l q ≡ value a l' q'
  same a l l' q q' = T.rec2 (ST.squash₂ _ _) (λ p h → test p h first)
    (Left.same {f = fst a ∘ fst D} l l')
    (Last.same {f = fst a ∘ fst (η 13) ∘ fst (η 14)} q q')
    where
    test : l ≡ l' → Path ((x : S₊ 19) → fst a (fst (η 13) (fst s x)) ≡ pt Z)
      (λ x → q (fst (η 15) x)) (λ x → q' (fst (η 15) x)) →
      (t : ∥ Scalar.Right a ∥₂) →
      ST.rec ST.squash₂ (λ e → ∣ Scalar.value a l e q ∣₂) t ≡
      ST.rec ST.squash₂ (λ e → ∣ Scalar.value a l' e q' ∣₂) t
    test p h = ST.elim (λ _ → ST.isSetPathImplicit) λ e →
      pointed conn _ _ (funExt λ
        { north → refl
        ; south → refl
        ; (merid x i) k → (sym (p k (fst r x)) ∙ cong (λ m → fst a (fst m x)) e ∙ h k x) i })

  unique : (a b : P) → ∣ a ∣₂ ≡ ∣ b ∣₂ →
    (l : Scalar.Left a) (q : Scalar.Diagonal a) (l' : Scalar.Left b) (q' : Scalar.Diagonal b) →
    value a l q ≡ value b l' q'
  unique a b p l q l' q' = T.rec (ST.squash₂ _ _) (λ e → J
    (λ b _ → (t : Scalar.Left b) (u : Scalar.Diagonal b) → value a l q ≡ value b t u)
    (λ t u → same a l t q u) e l' q') (Iso.fun ST.PathIdTrunc₀Iso p)

module Traverse (x : ChangSource.Rep) (y : ChangRows.Rep) where
  open ChangDegrees.At x using (a; left)
  open ChangRows.At y using (b; second)
  open ChangValue.At x y using (diagonal; module Walk)
  module L = Adjunct (S₊∙ 19) Y

  first-route : Walk.Left → Walk.Fill
  first-route p = cong (_∘∙ r) p ∙ ΣPathP (refl , sym (rUnit refl))

  other-route : Walk.Right → Walk.Diagonal → Walk.Lower → Walk.Fill
  other-route e q w = ∘∙-assoc a D r ∙ cong (a ∘∙_) e ∙ sym (∘∙-assoc a (η 13) s)
      ∙ sym (∘∙-assoc (a ∘∙ η 13) (η 14) (η 15)) ∙ cong (_∘∙ η 15) q
      ∙ ∘∙-assoc (b ∘∙ U) (η 14) (η 15) ∙ ∘∙-assoc b U s
      ∙ cong (b ∘∙_) (sym (∘∙-assoc U (η 14) (η 15))) ∙ w

  walk : ∥ Walk.Left ∥₂ → ∥ Walk.Right ∥₂ → ∥ Walk.Diagonal ∥₂ → ∥ Walk.Lower ∥₂ → fst Target
  walk l e q w = ST.rec2 ST.squash₂ (λ p r' → ∣ L.map (sym p ∙ r') ∣₂)
    (ST.map first-route l) (ST.rec2 ST.squash₂ (λ i j → ST.map (other-route i j) w) e q)

  chosen = walk left first diagonal second

  private
    tail : (U ∘∙ η 14 ≡ const∙ _ _) → ∥ Walk.Lower ∥₂
    tail p = ∣ cong (b ∘∙_) (cong (_∘∙ η 15) p ∙ ΣPathP (refl , sym (rUnit refl)))
      ∙ snd (post∘∙ (S₊∙ 19) b) ∣₂

  abstract
    realize-tail : T.∥ Σ[ p ∈ (U ∘∙ η 14 ≡ const∙ _ _) ] tail p ≡ second ∥₁
    realize-tail = represented ST.squash₂ tail _ _

    projects : (c : P) → ∣ c ∣₂ ≡ letter → (l : Scalar.Left c) (q : Scalar.Diagonal c) →
      fst middle chosen ≡ value c l q
    projects c pc l q =
      T.rec (ST.squash₂ _ _) (λ (eb : collapse ∘∙ b ≡ const∙ (S₊∙ 17) Z) →
      T.rec (ST.squash₂ _ _) (λ { (w , pw) →
      T.rec (ST.squash₂ _ _) (λ { (m , pm) →
      T.rec (ST.squash₂ _ _) (λ { (n , pn) →
      T.rec (ST.squash₂ _ _) (λ { (e , pe) →
        let module F = TC.For a b D (η 13) U r (η 14) (η 15) (fst collapse) conn (λ z i → fst (eb i) z)
        in cong (fst middle) (cong₂ (λ z t → walk z t diagonal second) (sym pm) (sym pe)
          ∙ cong₂ (walk ∣ m ∣₂ ∣ e ∣₂) (sym pn) (sym pw))
        ∙ F.read m e n (cong (_∘∙ η 15) w ∙ ΣPathP (refl , sym (rUnit refl)))
        ∙ cong (λ t → ST.rec ST.squash₂ (λ k → ∣ F.R.value (F.short m) k (F.diagonal n) ∣₂) t) pe
        ∙ unique (collapse ∘∙ a) c (cong (fst Four.mid) (fst (snd x)) ∙ α-mid ∙ sym pc)
          (F.short m) (F.diagonal n) l q }) (from-set first) }) (from-set diagonal) })
          (from-set left) }) realize-tail)
          (Iso.fun (ST.PathIdTrunc₀Iso {a = collapse ∘∙ b} {b = const∙ _ _})
            (cong (ST.map (collapse ∘∙_)) (snd y) ∙ β-mid))

private
  pick : (z : fst (π'Gr 16 Y)) → ∥ Σ[ b ∈ (S₊∙ 17 →∙ Y) ] ∣ b ∣₂ ≡ z ∥₂
  pick = ST.elim (λ _ → ST.squash₂) (λ b → ∣ b , refl ∣₂)

  run : ∥ ChangSource.Rep ∥₂ → ∥ ChangRows.Rep ∥₂ → fst Target
  run = ST.rec2 ST.squash₂ Traverse.chosen

direct : fst Target
direct = run ChangSource.selected (pick β)

abstract
  projection : (c : P) → ∣ c ∣₂ ≡ letter → (l : Scalar.Left c) (q : Scalar.Diagonal c) →
    fst middle direct ≡ value c l q
  projection c pc l q = T.rec2 (ST.squash₂ _ _) (λ { (x , p) (y , t) →
    cong (fst middle) (cong₂ run (sym p) (sym t)) ∙ Traverse.projects x y c pc l q })
    (from-set ChangSource.selected) (from-set (pick β))

open import Cubical.Homotopy.Group.Base using (-Π)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import HigherStems.ScalarComposition using (source-degree; pinchMultiple; pinchMultiple-class)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Vanishing using (fifth-stem)
import CubicNullComponents as Null
import ChangMatrix

-- A closed scalar calculation on spheres alone.
c : P
c = -Π (pinchMultiple 6 (ν 8))

private
  open ChangDegrees using (d; δ)
  abstract
    marked : ∣ c ∣₂ ≡ letter
    marked = cong A.inv (sym (pinchMultiple-class 15 6 (ν 8)))

    killed : ∣ c ∘∙ D ∣₂ ≡ 1π' 16
    killed = cong ∣_∣₂ (sym (∘∙-assoc c d δ)) ∙ ordinary-source-degree 14 2 (c ∘∙ d)
      ∙ cong (pos 2 ℤ[ Four.B ]·_) (source-degree 15 2 c
          ∙ cong (pos 2 ℤ[ Four.B ]·_) (marked ∙ sym α-mid))
      ∙ sym (multiply Four.B (fst Four.mid ChangLetters.α) 2 2)
      ∙ sym (homPresℤ· Four.mid ChangLetters.α (pos 4))
      ∙ cong (fst Four.mid) ChangMatrix.first-column ∙ pres1 (snd Four.mid)

  l₀ : ∥ Scalar.Left c ∥₂
  l₀ = ST.map (λ p x i → fst (p i) x)
    (Null.Unique.canonical {A = S₊∙ 16} {D = Z} (fourth-stem 7) (c ∘∙ D) killed)

  q₀ : ∥ Scalar.Diagonal c ∥₂
  q₀ = ST.map (λ p x i → fst (p i) (fst (η 14) x))
    (Null.Unique.canonical {A = S₊∙ 17} {D = Z} (fifth-stem 6) (c ∘∙ η 13)
      (isContr→isProp (fourth-stem 7) _ _))

scalar : fst G
scalar = ST.rec2 ST.squash₂ (value c) l₀ q₀

abstract
  evaluate : fst middle direct ≡ scalar
  evaluate = T.rec2 (ST.squash₂ _ _) (λ { (l , p) (q , t) →
    projection c marked l q ∙ cong₂ (ST.rec2 ST.squash₂ (value c)) p t })
    (from-set l₀) (from-set q₀)
