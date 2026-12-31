{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthMooreTwenty where

-- The next group of the Moore comparison is a subgroup of the
-- three-torsion in the third stable stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; π'∘∙Hom)
import Cubical.Algebra.Group.Instances.IntMod
import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Third using (third-stem)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem)
open import HigherStems.ScalarComposition using (target-degree)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; finite-choice)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import HopfInvariantOne.Geometry.CofiberCogapConnectivity using (module Cogap)
open import MooreSixteenThird using (G; α; module U)
import MooreSixteen as M
open M.M using (d; X)
open IsGroupHom
open ST using (∣_∣₂)

H = π'Gr 19 X
private
  module K = Cogap d using (module Connectivity; cogap)

  module A = M.C.In 18 (11 , refl)
  δ = M.C.L.B→fib 18
  v = π'∘∙Hom 18 K.cogap
  s = fst (Stem.step 3 10)
  c : isConnectedFun 16 (fst d)
  c = isConnectedFunCancel' (fst d) (λ _ → tt) 16
    (isConnected→isConnectedFun _ (sphereConnected 16))
    (isConnected→isConnectedFun _ (isConnectedSubtr 16 1 (sphereConnected 16)))

  abstract
    onto : isSurjective v
    onto = post-surjective 18 K.cogap (isConnectedFunSubtr 20 11 _
      (K.Connectivity.cogap-connected 16 15 (sphereConnected 16) c))

    agrees : (x : fst G) → fst (M.C.L.fib→A 18) (fst v x) ≡ fst A.u x
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂
      (sym (∘∙-assoc (fst , refl) K.cogap g) ∙ cong (_∘∙ g) (ΣPathP (refl , sym (rUnit (snd d)))))

    acts : (z : fst (Stem.G 3 10)) → fst A.u (fst s z) ≡ pos 3 ℤ[ G ]· fst s z
    acts = ST.elim (λ _ → ST.isSetPathImplicit) λ g → target-degree g 3

    kernel : (z : fst G) → isInKer A.u z → Period 3 G z
    kernel z p = cong (pos 3 ℤ[ G ]·_) (sym (secEq s z)) ∙ sym (acts (invEq s z))
      ∙ cong (fst A.u) (secEq s z) ∙ p

    injective : isInjective δ
    injective x p = T.rec (ST.squash₂ _ _) (λ { (z , t) → sym t
      ∙ cong (fst (M.C.L.A→B 19)) (isContr→isProp (fourth-stem 10) z _) ∙ pres1 (snd (M.C.L.A→B 19)) })
      (M.C.L.Ker-B→fib⊂Im-A→B 18 x p)

    third : Period 3 G α
    third = sym (multiply G U.generator 3 8) ∙ U.period _

  module B = Generated G α 2 third using (hom)
  e = Torsion.scale G (π'-comm 17 {A = S₊∙ 16}) 8
  abstract
    code : (x : fst G) → Period 3 G x → Σ[ i ∈ Fin 3 ] fst B.hom i ≡ x
    code x p =
      let w , t = U.divide 2 8 refl x p
          n = pos (fst (invEq (fst (third-stem 11)) w))
      in n ℤ[ Cubical.Algebra.Group.Instances.IntMod.ℤGroup/ 3 ]· (1 , tt) ,
        homPresℤ· B.hom (1 , tt) n
          ∙ cong (n ℤ[ G ]·_) (Cubical.Algebra.Group.Base.GroupStr.·IdR (snd G) α)
          ∙ sym (homPresℤ· e U.generator n) ∙ cong (fst e) (U.generates w) ∙ t

    choice : (x : fst H) → T.∥ Σ[ i ∈ Fin 3 ] fst v (fst B.hom i) ≡ fst δ x ∥₁
    choice x = T.map (λ { (z , t) →
      let i , q = code z (kernel z (sym (agrees z) ∙ cong (fst (M.C.L.fib→A 18)) t
            ∙ M.C.L.Im-B→fib⊂Ker-fib→A 18 _ T.∣ x , refl ∣₁))
      in i , cong (fst v) q ∙ t }) (onto (fst δ x))

abstract
  period : (x : fst H) → Period 3 H x
  period x = isInjective→isMono δ injective
    (homPresℤ· δ x (pos 3) ∙ T.rec (ST.squash₂ _ _) (λ { (z , t) →
      cong (pos 3 ℤ[ π'Gr 18 M.C.L.fib ]·_) (sym t)
      ∙ send {n = 3} v z (kernel z (sym (agrees z) ∙ cong (fst (M.C.L.fib→A 18)) t
        ∙ M.C.L.Im-B→fib⊂Ker-fib→A 18 _ T.∣ x , refl ∣₁)) }) (onto (fst δ x))
      ∙ sym (pres1 (snd δ)))

  bound : Bound 3 (fst H)
  bound n f = T.map (λ s → (λ i → fst (s i)) , λ i j q →
    isInjective→isMono δ injective (sym (snd (s i)) ∙ cong (λ z → fst v (fst B.hom z)) q ∙ snd (s j)))
    (finite-choice (λ i → choice (f i)))
