{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicStabilization where

-- Count kernels of composites, then turn a sharp bound and a
-- compatible lift of a quotient chart into a direct product chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
open import StemThree.BoundTransfers using (group-extension)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import StemThree.CyclicPower using (module Generated)
open import CyclicTests using (module Test)
open IsGroupHom

module Composite {A B C : Group₀} (f : GroupHom A B) (g : GroupHom B C) where
  h = compGroupHom f g

  restrict : GroupHom (kerGroup h) (kerGroup g)
  fst restrict (x , p) = (fst f x , p)
  snd restrict = makeIsGroupHom (λ x y → kerGroup≡ g (pres· (snd f) (fst x) (fst y)))

  abstract
    fibre : {k : ℕ} → Bound k (Ker f) → Bound k (Ker restrict)
    fibre small l u = T.map (λ { (c , p) → c , λ i j r →
      kerGroup≡ restrict (kerGroup≡ h (cong fst (p i j r))) })
      (small l (λ i → fst (fst (u i)) , cong fst (snd (u i))))

    bound : {m n : ℕ} → Bound m (Ker g) → Bound n (Ker f) → Bound (m · n) (Ker h)
    bound outer inner = group-extension restrict (λ l u → outer l (λ i → fst restrict (u i))) (fibre inner)

combine : {A B G : Group₀} → Comm G → GroupHom A G → GroupHom B G → GroupHom (DirProd A B) G
fst (combine {G = G} c f g) (x , y) = GroupStr._·_ (snd G) (fst f x) (fst g y)
snd (combine {G = G} c f g) = makeIsGroupHom λ { (x , y) (z , t) →
  cong₂ (GroupStr._·_ (snd G)) (pres· (snd f) x z) (pres· (snd g) y t)
  ∙ AbGroupTheory.comm-4 (Group→AbGroup G c) (fst f x) (fst f z) (fst g y) (fst g t) }

module Cyclic {A B : Group₀} (c : Comm A) (f : GroupHom A B)
  (d : ℕ) (u : fst A) (period : pos (suc d) ℤ[ A ]· u ≡ GroupStr.1g (snd A))
  (zero : isInKer f u) (small : Bound (suc d) (Ker f)) (i : Fin (suc d))
  (cover : Test.Covers d i i) (nz : ¬ (pos (fst i) ℤ[ A ]· u ≡ GroupStr.1g (snd A))) where

  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module P = Generated A u d period
    module M = Test.For d i i cover P.hom nz nz

  abstract
    killed : (j : Fin (suc d)) → isInKer f (P.map j)
    killed j = homPresℤ· f u (pos (fst j)) ∙ cong (pos (fst j) ℤ[ B ]·_) zero
      ∙ rUnitℤ· B (pos (fst j))

  kernel : GroupEquiv (ℤGroup/ suc d) (kerGroup f)
  fst kernel = (λ j → P.map j , killed j) ,
    finite-equivalence (GroupStr.is-set (snd (kerGroup f))) small _
      (λ p → M.mono (cong fst p))
  snd kernel = makeIsGroupHom (λ i j → kerGroup≡ f (pres· (snd P.hom) i j))

  module Section {D : Group₀} (s : GroupHom D A) (e : GroupEquiv D B)
    (commute : (t : fst D) → fst f (fst s t) ≡ fst (fst e) t) where
    map = combine c P.hom s
    private
      abstract
        projects : (i : Fin (suc d)) (t : fst D) → fst f (fst map (i , t)) ≡ fst (fst e) t
        projects i t = pres· (snd f) _ _ ∙ cong₂ Y._·_ (killed i) (commute t) ∙ Y.·IdL _

        inj : isInjective map
        inj (i , t) p = ≡-× (M.mono (sym (X.·IdR _) ∙ cong (P.map i X.·_)
          (sym (cong (fst s) q ∙ pres1 (snd s))) ∙ p ∙ sym (pres1 (snd P.hom)))) q
          where
          q : t ≡ GroupStr.1g (snd D)
          q = isMono→isInjective (GroupEquiv→GroupHom e) (λ {x} {y} p → sym (retEq (fst e) x) ∙ cong (invEq (fst e)) p ∙ retEq (fst e) y) t
            (sym (projects i t) ∙ cong (fst f) p ∙ pres1 (snd f))

        onto : isSurjective map
        onto a = T.∣ (invEq (fst kernel) b , t) ,
          cong (X._· fst s t) (cong fst (secEq (fst kernel) b))
          ∙ sym (X.·Assoc _ _ _) ∙ cong (a X.·_) (X.·InvL _) ∙ X.·IdR _ ∣₁
          where
          t : fst D
          t = invEq (fst e) (fst f a)
          b : Ker f
          b = (a X.· X.inv (fst s t)) , pres· (snd f) _ _ ∙ cong (fst f a Y.·_)
            (presinv (snd f) _ ∙ cong Y.inv (commute t ∙ secEq (fst e) (fst f a))) ∙ Y.·InvR _

    chart : GroupEquiv (DirProd (ℤGroup/ suc d) D) A
    chart = BijectionIsoToGroupEquiv (bijIso map inj onto)
