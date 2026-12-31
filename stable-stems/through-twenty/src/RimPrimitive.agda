{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimPrimitive where

-- A lift to the James fibre of a nonzero suspension in π₁₀(S⁴)
-- is a indivisible generator modulo three after collapsing the rim.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (idGroupEquiv; makeIsGroupHom; GroupEquiv→GroupHom; idGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.JamesReading using (module M)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (ten-four; nine-three)
open import ThreeByThree using (send; Period)
import JamesPair
import FibreConeExcision as Excision
import RimColumns
import RimTen
import ThirdPrimitive
import InducedTransfer
open IsGroupHom

H = π'Gr 9 M.Q.fib
V = π'Gr 8 (S₊∙ 3)
p = M.Q.fib→A 9
r = π'∘∙Hom 9 M.rim
E = RimTen.E

private
  module K = Excision.Attachment 9 7 4 refl (sphereConnected 7) M.rim
    (isConnectedFunSubtr 5 5 _ M.rim-connected)
  module L = JamesPair.Quotient 8 7 3 refl (sphereConnected 7) M.rim
    (isConnectedFunSubtr 4 6 _ M.rim-connected)
  Q = π'Gr 9 K.Y
  q = π'∘∙Hom 9 K.j
  onto = L.surjects RimColumns.mono
  T₀ = π'Gr 9 (S₊∙ 4)
  C = ℤGroup/_
  P = DirProd (C 24) (C 3)
  module X = GroupStr (snd H)
  module Y = GroupStr (snd Q)
  module Z = GroupStr (snd T₀)
  eight = Torsion.scale H (π'-comm 8 {A = M.Q.fib}) 8

  abstract
    small : (v : fst P) → Period 24 P v
    small (u , v) = ≡-× (homPresℤ· l (u , v) (pos 24) ∙ Chart.period 23 (C 24) idGroupEquiv u)
      (homPresℤ· t (u , v) (pos 24) ∙ multiply (C 3) v 8 3 ∙
        cong (pos 8 ℤ[ C 3 ]·_) (Chart.period 2 (C 3) idGroupEquiv v) ∙ rUnitℤ· (C 3) (pos 8))
      where
      l : GroupHom P (C 24)
      l = fst , makeIsGroupHom (λ _ _ → refl)
      t : GroupHom P (C 3)
      t = snd , makeIsGroupHom (λ _ _ → refl)

    ten : (v : fst T₀) → Period 24 T₀ v
    ten v = cong (pos 24 ℤ[ T₀ ]·_) (sym (secEq (fst ten-four) v))
      ∙ send {n = 24} (GroupEquiv→GroupHom ten-four) _ (small (invEq (fst ten-four) v))

    rim : (v : fst H) → isInKer q v → Period 24 H v
    rim v k = T.rec (X.is-set _ _) (λ { (a , t) →
      cong (pos 24 ℤ[ H ]·_) (sym t)
      ∙ send {n = 24} r a (Chart.period 23 _ (third-stem 2) a) }) (K.kernel v k)

    cyclic : T.∥ Σ[ t ∈ fst Q ] ((x : fst Q) → T.∥ Σ[ n ∈ ℤ ] x ≡ n ℤ[ Q ]· t ∥₁) ∥₁
    cyclic = T.map (λ { (g , surj) →
      let h = π'∘∙Hom 9 g in
      fst h ST.∣ idfun∙ _ ∣₂ , λ x → T.map
        (λ { (a , t) → let n , e = πₙ'Sⁿ-gen-by-idfun 9 a in n ,
          sym t ∙ cong (fst h) e ∙ homPresℤ· h _ n }) (surj x) }) RimColumns.generator

module At (v : fst H) (z : fst V) (nz : ¬ (z ≡ 1π' 9)) (e : fst p v ≡ fst E z) where
  private
    abstract
      indivisible : (u : fst Q) → ¬ (fst q v ≡ pos 3 ℤ[ Q ]· u)
      indivisible u t = nz (sym (snd (inverse 3 8 2 5 refl) V z (Chart.period 2 _ nine-three z))
        ∙ cong (pos 2 ℤ[ V ]·_) eight-z ∙ rUnitℤ· V (pos 2))
        where
        eight-z : pos 8 ℤ[ V ]· z ≡ 1π' 9
        eight-z = T.rec (ST.squash₂ _ _) (λ { (a , s) →
          let b = v X.· X.inv (pos 3 ℤ[ H ]· a)
              k = pres· (snd q) v _ ∙ cong₂ Y._·_ t (presinv (snd q) _
                ∙ cong Y.inv (homPresℤ· q a (pos 3) ∙ cong (pos 3 ℤ[ Q ]·_) s)) ∙ Y.·InvR _
          in RimTen.at-vertex (fst eight b) (sym (multiply H b 3 8) ∙ rim b k)
            (pos 8 ℤ[ V ]· z)
            (cong (fst p) (pres· (snd eight) v _
               ∙ cong (fst eight v X.·_) (presinv (snd eight) _ ∙ cong X.inv (sym (multiply H a 8 3))))
            ∙ pres· (snd p) _ _
            ∙ cong₂ Z._·_ (homPresℤ· p v (pos 8) ∙ cong (pos 8 ℤ[ T₀ ]·_) e)
              (presinv (snd p) _ ∙ cong Z.inv (homPresℤ· p a (pos 24) ∙ ten _)
                ∙ GroupTheory.inv1g T₀)
            ∙ Z.·IdR _ ∙ sym (homPresℤ· E z (pos 8))) }) (onto u)

  module For {B : Group₀} (f : GroupHom H B)
      (period : (x : fst H) → Period 3 B (fst f x))
      (kills : (a : π' 10 (S₊∙ 7)) → isInKer f (fst r a)) where
    private
      module A = GroupStr (snd B)
      vanishes : (x : fst H) → isInKer q x → isInKer f x
      vanishes x k = T.rec (A.is-set _ _) (λ { (a , t) → cong (fst f) (sym t) ∙ kills a }) (K.kernel x k)

      module D = InducedTransfer.Along q idGroupHom f vanishes onto
      g = D.map
      abstract
        three : (t : fst Q) → Period 3 B (fst g t)
        three t = T.rec (A.is-set _ _) (λ { (x , s) →
          cong (pos 3 ℤ[ B ]·_) (D.value t x s) ∙ period x }) (onto t)

    abstract
      detects : isInKer f v → (x : fst H) → isInKer f x
      detects k x = T.rec (A.is-set _ _) (λ { (t , gen) →
        let module Test = ThirdPrimitive.Action (π'-comm 8 {A = K.Y}) g t (three t) in
        T.rec2 (A.is-set _ _) (λ { (n , s) (m , a) →
          sym (D.value _ x refl) ∙ cong (fst g) a ∙ homPresℤ· g t m
          ∙ cong (m ℤ[ B ]·_) (Test.detect _ indivisible (D.value _ v refl ∙ k) n s)
          ∙ rUnitℤ· B m }) (gen (fst q v)) (gen (fst q x)) }) cyclic
