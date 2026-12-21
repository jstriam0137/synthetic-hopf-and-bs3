{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangPair where

-- A relation between the two attaching maps gives a sphere in
-- S¹² ∪₂ e¹³ ∪η e¹⁴. Compute both upper-cell projections, including
-- the orientation of the middle cell.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; symDistr; cong-∙)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
import Cubical.HITs.Pushout as P
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; -Π)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import SuspendedClasses using (pointed)
open import NinthStemCandidate using (middle)
open import MooreEta using (M)
open import MooreEtaCell using (Y; i; η₁₂; attaching; inc)
import MooreMiddleCell as U
import StemSeven.EtaPre as Pre
import JamesExact

connected : isConnected 13 (typ M)
connected = isConnectedCofib 11 {f = fst middle}
  (isConnectedFunCancel' (fst middle) (λ _ → tt) 12
    (isConnected→isConnectedFun _ (sphereConnected 12))
    (isConnected→isConnectedFun _ (isConnectedSubtr 12 1 (sphereConnected 12))))

module Upper = JamesExact.Cell 10 connected 11 attaching
module Lower = JamesExact.Cell 10 (sphereConnected 12) 10 middle

module At (n : ℕ) where
  A = π'Gr (suc n) Y
  B = π'Gr (suc n) (S₊∙ 13)
  C = π'Gr (suc n) (S₊∙ 14)
  mid = π'∘∙Hom (suc n) U.collapse
  top = π'∘∙Hom (suc n) Upper.project

  module Fill (h : S₊∙ (suc n) →∙ S₊∙ 13) (g : S₊∙ (suc n) →∙ S₊∙ 12)
    (e : η₁₂ ∘∙ h ≡ middle ∘∙ g) where
    private
      X = S₊ (suc n)
      seam : (x : X) → fst attaching (fst h x) ≡ pt M
      seam x = cong (fst i) (cong (λ f → fst f x) e) ∙ sym (P.push (fst g x))
      path : (x : X) → pt Y ≡ fst inc (pt M)
      path x = P.push (fst h x) ∙ cong (fst inc) (seam x)

    lift : S₊∙ (suc (suc n)) →∙ Y
    fst lift north = pt Y
    fst lift south = fst inc (pt M)
    fst lift (merid x j) = path x j
    snd lift = refl

    private
      p = merid (pt (S₊∙ 12))
      q = fst U.collapse
      r = fst (suspFun∙ (fst g))
      abstract
        edge : (x : X) → cong q (path x) ≡ p ∙ sym (merid (fst g x))
        edge x = cong-∙ q (P.push (fst h x)) (cong (fst inc) (seam x))
          ∙ cong (p ∙_) (cong-∙ (fst (U.collapse ∘∙ inc))
              (cong (fst i) (cong (λ f → fst f x) e)) (sym (P.push (fst g x)))
            ∙ sym (lUnit (sym (merid (fst g x)))))

        reverse : (x : X) → cong q (path x) ≡ sym (cong r (merid x ∙ sym (merid (pt (S₊∙ (suc n))))))
        reverse x = edge x ∙ cong (λ z → merid z ∙ sym (merid (fst g x))) (sym (snd g))
          ∙ sym (symDistr (merid (fst g x)) (sym (merid (fst g (pt (S₊∙ (suc n)))))))
          ∙ cong sym (sym (cong-∙ r (merid x) (sym (merid (pt (S₊∙ (suc n)))))))

    abstract
      first : fst mid ∣ lift ∣₂ ≡ GroupStr.inv (snd B) ∣ suspMap n g ∣₂
      first = pointed (isConnectedSubtr 3 11 (sphereConnected 13)) (U.collapse ∘∙ lift)
        (-Π (suspFun∙ (fst g))) (funExt λ
          { north → refl ; south → refl ; (merid x j) k → reverse x k j })
        ∙ cong ∣_∣₂ (cong -Π (Pre.With.to-normal g))

      second : fst top ∣ lift ∣₂ ≡ ∣ suspMap n h ∣₂
      second = pointed (isConnectedSubtr 3 12 (sphereConnected 14)) (Upper.project ∘∙ lift)
        (suspFun∙ (fst h)) (funExt λ
          { north → refl ; south → refl ; (merid x j) k →
            (cong-∙ (fst Upper.project) (P.push (fst h x)) (cong (fst inc) (seam x))
              ∙ sym (rUnit (merid (fst h x)))) k j })
        ∙ cong ∣_∣₂ (Pre.With.to-normal h)
