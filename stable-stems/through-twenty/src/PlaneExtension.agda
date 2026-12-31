{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PlaneExtension where

-- A group of at most eight elements maps onto a Klein group.
-- Fix an involution over the first axis and a lift of the second.
-- Its order decides the group. In the split case the remaining
-- generator is any nonzero involution in the kernel.
open import Cubical.Foundations.Prelude hiding (Cube)
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq; rCancelIsEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso; compIso; idIso)
open import Cubical.Data.Nat using (ℕ; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (prodIso; ≡-×)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (Period)
open import SplitKernel using (C₂; Klein; Cube; e₁; e₂)
open import CyclicStabilization using (combine)
open IsGroupHom

C₄ = ℤGroup/ 4
Line = DirProd C₂ C₄

private
  module K = GroupStr (snd Klein)
  module F = GroupStr (snd C₂)
  o = F.1g

  single : {G : Group₀} (x : fst G) (p : Period 2 G x) →
    ¬ (x ≡ GroupStr.1g (snd G)) → isInjective (Generated.hom G x 1 p)
  single {G} x p nonzero = ℤ/2-elim {A = λ i → isInKer (Generated.hom G x 1 p) i → i ≡ o}
    (λ _ → refl) (λ t → Empty.rec (nonzero (sym (GroupStr.·IdR (snd G) x) ∙ t)))

abstract
  exhaust : {G H : Group₀} {m : ℕ} (e : Fin m ≃ fst G) (small : Bound m (fst H))
    (f : GroupHom G H) → isInjective f → GroupEquiv G H
  exhaust {G} {H} e small f inj = (fst f , rCancelIsEquiv (fst f) (fst e)
    (finite-equivalence (GroupStr.is-set (snd H)) small (λ i → fst f (fst e i))
      (λ {i} {j} q → sym (retEq e i) ∙ cong (invEq e)
        (isInjective→isMono f inj {fst e i} {fst e j} q) ∙ retEq e j))
    (snd e)) , snd f

  marked : {G H : Group₀} {m : ℕ} (e : Fin m ≃ fst G) (small : Bound m (fst H))
    (f : GroupHom G H) (p : isInjective f) (x : fst G) →
    fst (fst (exhaust e small f p)) x ≡ fst f x
  marked e small f p x = refl

module At {G : Group₀} (c : Comm G) (small : Bound 8 (fst G))
  (h : GroupHom G Klein) (x a : fst G) (two : Period 2 G x) (four : Period 4 G a)
  (first : fst h x ≡ e₁) (second : fst h a ≡ e₂) where
  private
    module A = GroupStr (snd G)
    module X = Generated G x 1 two
    module Q = Generated G a 3 four

    abstract
      read-x : (i : fst C₂) → fst h (X.map i) ≡ (i , o)
      read-x = ℤ/2-elim {A = λ i → fst h (X.map i) ≡ (i , o)}
        (pres1 (snd h)) (cong (fst h) (A.·IdR _) ∙ first)

      read-a : (i : fst C₄) → fst h (Q.map i) ≡ pos (fst i) ℤ[ Klein ]· e₂
      read-a i = homPresℤ· h a (pos (fst i)) ∙ cong (pos (fst i) ℤ[ Klein ]·_) second

  module Cyclic (live : ¬ Period 2 G a) where
    map = combine c X.hom Q.hom
    private
      abstract
        cover : (i : fst C₂) (j : fst C₄) → isInKer map (i , j) →
          (i , j) ≡ GroupStr.1g (snd Line)
        cover i j p = choose j (cong₂ K._·_ (sym (read-x i)) (sym (read-a j))
          ∙ sym (pres· (snd h) (X.map i) (Q.map j)) ∙ cong (fst h) p ∙ pres1 (snd h)) p
          where
          choose : (k : fst C₄) → (i , o) K.· (pos (fst k) ℤ[ Klein ]· e₂) ≡ K.1g →
            isInKer map (i , k) → (i , k) ≡ GroupStr.1g (snd Line)
          choose (0 , _) t _ = ≡-× (sym (F.·IdR i) ∙ cong fst t) refl
          choose (1 , _) t _ = Empty.rec (snotz (cong (λ u → fst (snd u)) t))
          choose (2 , _) t s = Empty.rec (live
            (sym (A.·IdL _) ∙ cong (A._· Q.map (2 , tt)) (cong X.map (sym (cong fst t) ∙ F.·IdR i)) ∙ s))
          choose (3 , _) t _ = Empty.rec (snotz (cong (λ u → fst (snd u)) t))
          choose (4 , ()) _ _

    chart : GroupEquiv Line G
    chart = exhaust (isoToEquiv (invIso (Iso-Fin×Fin-Fin· {2} {4}))) small map
      (λ { (i , j) → cover i j })

    abstract
      first-axis : fst (fst chart) ((1 , tt) , (0 , tt)) ≡ x
      first-axis = marked (isoToEquiv (invIso (Iso-Fin×Fin-Fin· {2} {4}))) small map
        (λ { (i , j) → cover i j }) ((1 , tt) , (0 , tt)) ∙ A.·IdR _ ∙ A.·IdR x

      second-axis : fst (fst chart) ((0 , tt) , (1 , tt)) ≡ a
      second-axis = marked (isoToEquiv (invIso (Iso-Fin×Fin-Fin· {2} {4}))) small map
        (λ { (i , j) → cover i j }) ((0 , tt) , (1 , tt)) ∙ A.·IdL _ ∙ A.·IdR a

  module Split (p : Period 2 G a) (y : fst G) (py : Period 2 G y) (zero : isInKer h y)
    (live : ¬ (y ≡ A.1g)) where
    private
      module P = Generated G a 1 p
      module Y = Generated G y 1 py
      g = combine c P.hom Y.hom
    map = combine c X.hom g
    private
      abstract
        read : (i j k : fst C₂) → fst h (fst map (i , j , k)) ≡ (i , j)
        read i j k = pres· (snd h) (X.map i) (fst g (j , k)) ∙ cong₂ K._·_ (read-x i)
          (pres· (snd h) (P.map j) (Y.map k) ∙ cong₂ K._·_ b d ∙ K.·IdR _)
          ∙ ≡-× (F.·IdR i) (F.·IdL j)
          where
          b : fst h (P.map j) ≡ (o , j)
          b = ℤ/2-elim {A = λ u → fst h (P.map u) ≡ (o , u)} (pres1 (snd h))
            (cong (fst h) (A.·IdR _) ∙ second) j
          d : isInKer h (Y.map k)
          d = homPresℤ· h y (pos (fst k)) ∙ cong (pos (fst k) ℤ[ Klein ]·_) zero
            ∙ rUnitℤ· Klein (pos (fst k))

        inject : isInjective map
        inject (i , j , k) t = ≡-× (cong fst s) (≡-× (cong snd s) (single y py live k
          (sym (A.·IdL _ ∙ A.·IdL _) ∙ cong (λ u → fst map (fst u , snd u , k)) (sym s) ∙ t)))
          where
          s : (i , j) ≡ K.1g
          s = sym (read i j k) ∙ cong (fst h) t ∙ pres1 (snd h)

    chart : GroupEquiv Cube G
    chart = exhaust (isoToEquiv (invIso (compIso (prodIso idIso (Iso-Fin×Fin-Fin· {2} {2}))
      (Iso-Fin×Fin-Fin· {2} {4})))) small map inject
