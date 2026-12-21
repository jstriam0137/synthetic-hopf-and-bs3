{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedLift where

-- A cyclic quotient with a marked lift splits off. One can also
-- apply this to the n-torsion subgroups when n kills the kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fone)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module At; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import CyclicStabilization using (combine)
open import ThreeByThree using (send; Period)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import Cubical.HITs.PropositionalTruncation as T
open IsGroupHom

module Split {A Y K : Group₀} (comm : Comm A) (f : GroupHom A Y)
  (k : GroupEquiv K (kerGroup f)) (m : ℕ)
  (let n = suc (suc m)) (e : GroupEquiv (ℤGroup/ n) Y)
  (a : fst A) (period : Period n A a) (mark : fst f a ≡ fst (fst e) fone) where
  private
    module X = GroupStr (snd A)
    module V = GroupStr (snd Y)
    module Z = GroupStr (snd K)
    module E = Chart (suc m) Y e
    module P = Generated A a (suc m) period
    j : GroupHom K A
    fst j i = fst (fst (fst k) i)
    snd j = makeIsGroupHom λ i l → cong fst (pres· (snd k) i l)
    h = combine comm j P.hom

    abstract
      section : (t : Fin n) → fst f (P.map t) ≡ fst (fst e) t
      section t = homPresℤ· f a (pos (fst t)) ∙ cong (pos (fst t) ℤ[ Y ]·_) mark
        ∙ cong (λ i → pos (fst i) ℤ[ Y ]· E.generator) (sym (retEq (fst e) t))
        ∙ E.generates _

      projects : (i : fst K) (t : Fin n) → fst f (fst h (i , t)) ≡ fst (fst e) t
      projects i t = pres· (snd f) _ _
        ∙ cong₂ V._·_ (snd (fst (fst k) i)) (section t) ∙ V.·IdL _

    read : fst A → Fin n
    read x = invEq (fst e) (fst f x)
    residual : fst A → Ker f
    residual x = (x X.· X.inv (P.map (read x))) , pres· (snd f) _ _ ∙ cong (fst f x V.·_)
      (presinv (snd f) _ ∙ cong V.inv (section (read x) ∙ secEq (fst e) (fst f x))) ∙ V.·InvR _
    decode : fst A → fst K × Fin n
    decode x = invEq (fst k) (residual x) , read x

    abstract
      sec : (x : fst A) → fst h (decode x) ≡ x
      sec x = cong (X._· P.map (read x)) (cong fst (secEq (fst k) (residual x)))
        ∙ sym (X.·Assoc _ _ _) ∙ cong (x X.·_) (X.·InvL _) ∙ X.·IdR _

      ret : (v : fst K × Fin n) → decode (fst h v) ≡ v
      ret (i , t) = ≡-× (cong (invEq (fst k)) (kerGroup≡ f
        (cong (λ b → fst h (i , t) X.· X.inv (P.map b)) q
          ∙ sym (X.·Assoc _ _ _) ∙ cong (fst j i X.·_) (X.·InvR _) ∙ X.·IdR _))
        ∙ retEq (fst k) i) q
        where
        q : read (fst h (i , t)) ≡ t
        q = cong (invEq (fst e)) (projects i t) ∙ retEq (fst e) t

  chart : GroupEquiv (DirProd K (ℤGroup/ n)) A
  chart = GroupIso→GroupEquiv (iso (fst h) decode sec ret , snd h)

  abstract
    first : (i : fst K) → fst (fst chart) (i , GroupStr.1g (snd (ℤGroup/ n))) ≡ fst (fst (fst k) i)
    first i = X.·IdR _

    last : fst (fst chart) (Z.1g , fone) ≡ a
    last = cong₂ X._·_ (pres1 (snd j)) (X.·IdR a) ∙ X.·IdL _

    projection : (i : fst K) (t : Fin n) → fst f (fst (fst chart) (i , t)) ≡ fst (fst e) t
    projection = projects

module Restricted {A Y K : Group₀} (ca : Comm A) (cy : Comm Y) (f : GroupHom A Y)
  (k : GroupEquiv K (kerGroup f)) (m : ℕ)
  (let n = suc (suc m)) (kill : (u : fst K) → Period n K u) where
  open At ca cy f n
  private
    j : GroupHom K A
    fst j i = fst (fst (fst k) i)
    snd j = makeIsGroupHom λ i l → cong fst (pres· (snd k) i l)

    into : fst K → Ker restriction
    into i = (fst j i , send {n = n} j i (kill i)) ,
      kerGroup≡ Y.scale (snd (fst (fst k) i))

    forget : Ker restriction → Ker f
    forget ((x , _) , p) = x , cong fst p

    reduced : GroupEquiv K (kerGroup restriction)
    reduced = GroupIso→GroupEquiv (iso into (λ x → invEq (fst k) (forget x))
      (λ x → kerGroup≡ restriction (kerGroup≡ X.scale (cong fst (secEq (fst k) (forget x)))))
      (λ i → cong (invEq (fst k)) (kerGroup≡ f refl) ∙ retEq (fst k) i) ,
      makeIsGroupHom λ i l → kerGroup≡ restriction (kerGroup≡ X.scale (pres· (snd j) i l)))

    include : GroupHom X.group A
    include = fst , makeIsGroupHom λ _ _ → refl

  module AtMark (e : GroupEquiv (ℤGroup/ n) Y.group) (a : fst A)
    (period : Period n A a) (mark : fst f a ≡ fst (fst (fst e) fone)) where
    open Split {A = X.group} (λ x y → kerGroup≡ X.scale (ca (fst x) (fst y)))
      restriction reduced m e (a , period)
      (kerGroup≡ X.scale (homPresℤ· include (a , period) (pos n) ∙ period))
      (kerGroup≡ Y.scale mark) public using (chart; first; last; projection)

-- A map annihilating the kernel descends along a surjection, without
-- choosing representatives. In particular multiplication by an exponent
-- of the kernel gives a canonical transfer in the opposite direction.
module Descend {A Y B : Group₀} (f : GroupHom A Y) (onto : isSurjective f)
  (h : GroupHom A B) (kill : (x : fst A) → isInKer f x → isInKer h x) where
  private
    module X = GroupStr (snd A)
    module V = GroupStr (snd Y)
    module Z = GroupStr (snd B)
    module D = GroupTheory B

    abstract
      same : (x y : fst A) → fst f x ≡ fst f y → fst h x ≡ fst h y
      same x y p = D.·CancelR (Z.inv (fst h y))
        (cong (fst h x Z.·_) (sym (presinv (snd h) y))
          ∙ sym (pres· (snd h) _ _)
          ∙ kill (x X.· X.inv y) (pres· (snd f) _ _
            ∙ cong₂ V._·_ p (presinv (snd f) y) ∙ V.·InvR _)
          ∙ sym (Z.·InvR _))

    read : (u : fst Y) → isInIm f u → fst B
    read u = T.rec→Set Z.is-set (λ x → fst h (fst x))
      (λ { (x , p) (y , q) → same x y (p ∙ sym q) })

    value : fst Y → fst B
    value u = read u (onto u)

    abstract
      reduces : (u : fst Y) (x : fst A) → fst f x ≡ u → value u ≡ fst h x
      reduces u x p = cong (read u) (T.squash₁ (onto u) T.∣ x , p ∣₁)

  hom : GroupHom Y B
  fst hom = value
  snd hom = makeIsGroupHom λ u v → T.rec2 (Z.is-set _ _) (λ { (x , p) (y , q) →
    reduces _ (x X.· y) (pres· (snd f) x y ∙ cong₂ V._·_ p q)
      ∙ pres· (snd h) x y ∙ cong₂ Z._·_ (sym (reduces u x p)) (sym (reduces v y q)) })
    (onto u) (onto v)

  along : (x : fst A) → fst hom (fst f x) ≡ fst h x
  along x = reduces _ x refl
