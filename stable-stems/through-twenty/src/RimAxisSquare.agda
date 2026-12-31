{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimAxisSquare where

-- The exceptional square on the S¹⁰ axis of the rim fibre.
-- At odd primes, extending the mixed product suffices. The other
-- input is an ordinary Whitehead product in π₁₃(S⁴).

open import Cubical.Foundations.Prelude
import Cubical.HITs.Pushout as P

private module RimFamily where
  -- A product extension along a rim propagates to all maps in the
  -- range of the half-smash comparison. The loop acting in each fibre
  -- is conjugated by the moving basepoint in the bottom space.

  private module HalfSmashLift where
    -- A low-dimensional family in F may be lifted through a fibrewise
    -- action on X × A if A approximates its parameter and the unreduced
    -- action has contractible total pushout.

    private module RestrictedPushout where
      -- Restricting the parameter of an X-indexed cone to an m-connected
      -- approximation costs no information below connectivity m + conn X.
      open import Cubical.Foundations.Equiv using (fiber)
      open import Cubical.Foundations.Isomorphism using (Iso)
      open import Cubical.Foundations.HLevels
      open import Cubical.Data.Nat using (ℕ; suc; _+_)
      open import Cubical.Data.Sigma using (_×_)
      open import Cubical.Data.Unit using (Unit; tt)
      import Cubical.HITs.Truncation as T
      open import Cubical.Homotopy.Connected

      module At {X A B F : Type₀} (d : A → B) (r : X × B → F)
                (m k : ℕ) (dc : isConnectedFun (suc m) d) (xc : isConnected k X) where
        private
          n = suc m + k
          U = P.Pushout {A = X × A} snd (λ p → r (fst p , d (snd p)))
          V = P.Pushout (λ p → tt , snd p) r
          Z = T.hLevelTrunc n U
          v : U → V
          v (P.inl a) = P.inl (tt , d a)
          v (P.inr x) = P.inr x
          v (P.push (x , a) j) = P.push (x , d a) j

          Cone : B → Type₀
          Cone b = fiber (λ (z : Unit → Z) (_ : X) → z tt) (λ x → T.∣ P.inr (r (x , b)) ∣)
          low : (b : B) → isOfHLevel (suc m) (Cone b)
          low b = isOfHLevelPrecomposeConnected (suc m) k
            (λ _ → Z , T.isOfHLevelTrunc n) (λ _ → tt)
            (isConnected→isConnectedFun k xc) _

          iso = elim.isIsoPrecompose d (suc m) (λ b → Cone b , low b) dc
          unit : (a : A) → Cone (d a)
          unit a = (λ _ → T.∣ P.inl a ∣) , (λ i x → T.∣ P.push (x , a) i ∣)
          cone = Iso.inv iso unit
          on : (a : A) → cone (d a) ≡ unit a
          on = funExt⁻ (Iso.sec iso unit)

          z : V → Z
          z (P.inl (tt , b)) = fst (cone b) tt
          z (P.inr x) = T.∣ P.inr x ∣
          z (P.push (x , b) j) = snd (cone b) j x
          same : (u : U) → z (v u) ≡ T.∣ u ∣
          same (P.inl a) i = fst (on a i) tt
          same (P.inr x) = refl
          same (P.push (x , a) j) i = snd (on a i) j x

        abstract
          connected : isContr V → isConnected n U
          connected h = z (fst h) , T.elim (λ _ → isOfHLevelPath n (T.isOfHLevelTrunc n) _ _)
            (λ u → cong z (snd h (v u)) ∙ same u)

    private module SectionCone where
      -- Collapsing a section before attaching a cone gives the same
      -- pushout as leaving the section and projecting onto it.
      open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit)
      open import Cubical.Foundations.Function using (idfun; _∘_)
      open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso; compIso)
      open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEquiv)
      open import Cubical.Data.Unit using (Unit; tt)

      private
        term : {A : Type₀} → A → Unit
        term _ = tt

      module At {A B F : Type₀} (i : A → B) (p : B → A) (e : (a : A) → a ≡ p (i a))
                (q : P.cofib i → F) where
        private
          open P.3x3-span
          diag : P.3x3-span
          A00 diag = Unit
          A02 diag = A
          A04 diag = A
          A20 diag = Unit
          A22 diag = A
          A24 diag = B
          A40 diag = Unit
          A42 diag = Unit
          A44 diag = F
          f10 diag = term
          f12 diag = idfun A
          f14 diag = p
          f30 diag = term
          f32 diag = term
          f34 diag = q ∘ P.inr
          f01 diag = term
          f21 diag = term
          f41 diag = term
          f03 diag = idfun A
          f23 diag = i
          f43 diag _ = q (P.inl tt)
          H11 diag _ = refl
          H13 diag = e
          H31 diag _ = refl
          H33 diag a = cong q (P.push a)

          toF = P.PushoutAlongEquiv (idEquiv Unit) (f43 diag)
          vertex = P.PushoutAlongEquiv (idEquiv A) term
          vertex' = P.PushoutAlongEquiv (idEquiv Unit) term
          edge = P.pushoutIdfunEquiv (term {A = A})

          right : F → A4□ diag
          right = P.inr
          agree : (x : P.cofib i) → Iso.fun toF (f3□ diag x) ≡ q x
          agree (P.inl tt) = refl
          agree (P.inr x) = refl
          agree (P.push a j) k =
            (cong-∙ (Iso.fun toF) (P.push tt) (cong right (H33 diag a)) ∙ sym (lUnit _)) k j

          byRows = P.pushoutIso (f1□ diag) (f3□ diag) term q (idEquiv _)
            (invEquiv edge) (isoToEquiv toF)
            refl (funExt agree)
          byColumns = P.pushoutIso (f□1 diag) (f□3 diag) (idfun Unit)
            (λ _ → f□3 diag (P.inr tt)) (isoToEquiv vertex)
            (isoToEquiv vertex') (idEquiv _) refl
            (funExt λ x → cong (f□3 diag) (sym (Iso.ret vertex x)))

        abstract
          compare : P.cofib q ≃ P.Pushout p (q ∘ P.inr)
          compare = isoToEquiv (compIso (invIso byRows) (compIso (invIso (3x3-Iso diag))
            (compIso byColumns (P.PushoutAlongEquiv (idEquiv Unit) _))))

    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (fiber; idIsEquiv; equivToIso)
    open import Cubical.Foundations.Isomorphism using (Iso; invIso)
    open import Cubical.Data.Sigma using (_×_; fiberProjIso)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Homotopy.Connected
    open import HopfInvariantOne.Geometry.CofiberCogapConnectivity using (module Cogap)

    module At (X F : Pointed₀) {A B : Type₀} (d : A → B) (r : typ X × B → typ F)
              (dc : isConnectedFun 4 d) (xc : isConnected 8 (typ X))
              (fc : isConnected 8 (typ F))
              (blank : isContr (P.Pushout (λ p → tt , snd p) r)) where
      i : A → typ X × A
      i a = pt X , a
      D = P.cofib∙ i
      private
        proj : (z : A) → Iso (fiber (snd {A = typ X} {B = λ _ → A}) z) (typ X)
        Iso.fun (proj z) u = fst (fst u)
        Iso.inv (proj z) x = (x , z) , refl
        Iso.sec (proj z) x = refl
        Iso.ret (proj z) ((x , _) , p) j = (x , p (~ j)) , λ k → p (~ j ∨ k)

        abstract
          source : isConnected 8 (typ D)
          source = isConnectedCofib 6 (isConnectedFunCancel' i snd 7
            (λ z → isConnectedRetractFromIso 8 (proj z) xc)
            (isEquiv→isConnected (idfun A) (idIsEquiv A) 7))

        module R = RestrictedPushout.At d r 3 8 dc xc using (connected)

      module For (q : D →∙ F) (e : (x : typ X) (a : A) → fst q (P.inr (x , a)) ≡ r (x , d a)) where
        private
          module B' = Cogap q using (module Connectivity; cogap; quotient)
          module S = SectionCone.At i snd (λ _ → refl) (fst q) using (compare)
          C = P.cofib∙ (fst q)
          abstract
            high : isConnected 12 (typ C)
            high = isConnectedRetractFromIso 12 (equivToIso S.compare)
              (subst (λ f → isConnected 12 (P.Pushout snd f))
                (sym (funExt λ p → e (fst p) (snd p))) (R.connected blank))

            initial : isConnectedFun 7 (fst q)
            initial = isConnectedFunCancel' (fst q) (λ _ → tt) 7
              (isConnected→isConnectedFun 8 fc)
              (isConnected→isConnectedFun 7 (isConnectedSubtr 7 1 source))

        abstract
          high-map : isConnectedFun 11 (fst q)
          high-map = isConnectedComp fst (fst B'.cogap) 11
            (λ z → isConnectedRetractFromIso 11
              (invIso (fiberProjIso _ (λ x → fst B'.quotient x ≡ pt C) z)) (isConnectedPath 11 high _ _))
            (isConnectedFunSubtr 11 2 _ (B'.Connectivity.cogap-connected 7 6 source initial))

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (fiber; invEquiv; idIsEquiv)
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv; isPropΠ)
  open import Cubical.Foundations.Path using (compPathl-cancel)
  open import Cubical.Foundations.GroupoidLaws using (doubleCompPath-elim')
  open import Cubical.Foundations.Transport using (substInPathsR)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Unit using (Unit; tt)
  open import Cubical.Data.Sigma using (_×_; ΣPathP)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected
  open import HopfKernel.AttachmentKernel using (post-surjective)

  private
    term : {A : Type₀} → A → Unit
    term _ = tt

  module At (X Y : Pointed₀) {A : Type₀} (f : typ X → typ Y)
            (a : A → pt Y ≡ pt Y) where
    C = P.cofib∙ f
    W = Ω C
    g : typ Y → typ C
    g = P.inr
    K = fiber g (pt C)
    gap : typ X → K
    gap x = f x , sym (P.push x)
    F : Pointed₀
    F = K , gap (pt X)

    private
      D : typ C → Type₀
      D u = u ≡ pt C

      left : typ X × typ W → Unit × typ W
      left = P.PushoutΣL term f D
      right : typ X × typ W → K
      right = P.PushoutΣR term f D

      abstract
        blank : isContr (P.Pushout left right)
        blank = isOfHLevelRespectEquiv 0 (P.ΣPushout≃PushoutΣ term f D)
          ((pt C , refl) , λ { (x , p) i → p (~ i) , λ j → p (~ i ∨ j) })

      act : K → typ W → K
      act (y , p) w = y , p ∙ w

      turn : (x : K) → fst x ≡ fst x → typ W
      turn (y , q) p = sym q ∙∙ cong g p ∙∙ q

      abstract
        fixed : (x : K) (p : fst x ≡ fst x) → act x (turn x p) ≡ x
        fixed (y , q) p = cong (y ,_) (cong (q ∙_) (doubleCompPath-elim' (sym q) (cong g p) q)
          ∙ compPathl-cancel q (cong g p ∙ q))
          ∙ ΣPathP (p , λ i → compPath-filler' (cong g p) q (~ i))

        acts : (x : typ X) (w : typ W) → act (gap x) w ≡ right (x , w)
        acts x w = cong (f x ,_) (sym (substInPathsR (P.push x) w))

    module Given (xc : isConnected 8 (typ X)) (fc : isConnected 8 K)
                 (ac : isConnectedFun 4 a) (gc : isConnectedFun 5 g)
                 (T' : Pointed₀) (v : T' →∙ F)
                 (m : typ X → typ T' → K)
                 (m₀ : (t : typ T') → m (pt X) t ≡ fst v t)
                 (m₁ : (x : typ X) → m x (pt T') ≡ gap x)
                 (n : typ Y → typ T' → typ Y)
                 (n₀ : (t : typ T') → n (pt Y) t ≡ fst (fst v t))
                 (n₁ : (y : typ Y) → n y (pt T') ≡ y) where
      private
        b : typ T' → K
        b t = m (pt X) t
        l : typ T' → typ Y → typ Y
        l t y = n y t
        w : (t : typ T') → l t (pt Y) ≡ fst (b t)
        w t = n₀ t ∙ cong fst (sym (m₀ t))
        p : (t : typ T') → A → fst (b t) ≡ fst (b t)
        p t z = sym (w t) ∙∙ cong (l t) (a z) ∙∙ w t
        d : typ T' → A → typ W
        d t = turn (b t) ∘ p t

        abstract
          dc : isConnectedFun 4 (d (pt T'))
          dc = isConnectedComp _ _ 4 (isConnectedCong' 4 g gc (snd (b (pt T'))))
            (isConnectedComp _ a 4 (isConnectedCong' 4 (l (pt T')) lc (w (pt T'))) ac)
            where
            lc : isConnectedFun 5 (l (pt T'))
            lc = subst (isConnectedFun 5) (sym (funExt n₁)) (isEquiv→isConnected (idfun _) (idIsEquiv _) 5)

        module H = HalfSmashLift.At X F (d (pt T')) right dc xc fc blank using (module For; D)

        u : typ H.D → typ T' → K
        u (P.inl tt) t = b t
        u (P.inr (x , z)) t = act (m x t) (d t z)
        u (P.push z j) t = fixed (b t) (p t z) (~ j)

        q : H.D →∙ F
        q = (λ x → u x (pt T')) , m₀ (pt T') ∙ snd v
        module L = H.For q (λ x z → cong (λ k → act k (d (pt T') z)) (m₁ x) ∙ acts x _) using (high-map)

      Extends : (S₊∙ 10 →∙ F) → Type₀
      Extends s = T.∥ Σ[ h ∈ (S₊ 10 → typ T' → K) ]
        ((x : S₊ 10) → h x (pt T') ≡ fst s x) ×
        ((t : typ T') → h (ptSn 10) t ≡ fst v t) ∥₁

      abstract
        extend : (s : S₊∙ 10 →∙ F) → Extends s
        extend s = T.rec T.squash₁ (λ { (z , h) → descend z h })
          (post-surjective 9 q L.high-map ST.∣ s ∣₂)
          where
          descend : (z : ST.∥ S₊∙ 10 →∙ H.D ∥₂) →
            ST.map (q ∘∙_) z ≡ ST.∣ s ∣₂ → Extends s
          descend = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
            (λ x e → T.map (λ h → (u ∘ fst x) , (λ y → cong (λ z → fst z y) h) ,
              (λ t → cong (λ z → u z t) (snd x) ∙ m₀ t))
              (Iso.fun (ST.PathIdTrunc₀Iso {a = q ∘∙ x} {b = s}) e))

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.Join as J
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import StemSeven.JamesReading using (module M)
import JamesPair
open import ThreeByThree using (Period)

import WhiteheadMultiple as Product

module Pair = JamesPair.At M.rim M.rim-connected
F = M.Q.fib
private
  module Low = Product.At 2 using (module Multiple; W)
  module Mix = Product.At 5 using (module Multiple)
  module Top = Product.At 8 using (module Multiple; W)
module A = Low.Multiple 8
module B = Mix.Multiple 8
private module C = Top.Multiple 8 using (module For)

private
  X = J.join∙ (S₊∙ 3) (S₊∙ 3)
  Y = S₊∙ 4
  S = S₊∙ 10
  sphere = IsoSphereJoin 3 3
  module H = RimFamily.At X Y (fold⋁ ∘ M.J₂.W) (toSusp (S₊∙ 3)) using (module Given; g; gap)

  abstract
    xc : isConnected 8 (typ X)
    xc = isConnectedRetractFromIso 8 sphere (sphereConnected 7)
    fc : isConnected 8 (typ F)
    fc = isConnectedFun→isConnected 8 (isConnectedFunCancel (fst M.rim) (λ _ → tt) 7
      (isConnectedFunSubtr 7 3 _ M.rim-connected)
      (isConnected→isConnectedFun 8 (sphereConnected 7)))
    gc : isConnectedFun 5 H.g
    gc = inrConnected 5 (λ _ → tt) _ (isConnected→isConnectedFun 5 (isConnectedSubtr 5 3 xc))
    ac : isConnectedFun 4 (toSusp (S₊∙ 3))
    ac = isConnectedFunSubtr 4 2 _ (isConnectedσ 2 {A = S₊∙ 3} (sphereConnected 3))

  left : (S →∙ F) → Low.W →∙ Y
  fst (left s) (P.inl x) = x
  fst (left s) (P.inr t) = fst (fst s t)
  fst (left s) (P.push tt j) = fst (snd s (~ j))
  snd (left s) = refl

double : (S →∙ F) → Top.W →∙ F
double s = fst s ∘ fold⋁ , snd s

module At (s : S →∙ F) where
  module L = A.For (left s) using (Extends; extend)
  module R = B.For (Pair.f s)
  module K = C.For (double s)
  private
    v = s ∘∙ B.e

    abstract
      extend : R.Extends → L.Extends → K.Extends
      extend = T.rec2 T.squash₁ λ { (m , a , b) (n , c , d) →
        H.Given.extend xc fc ac gc S v (m ∘ Iso.fun sphere) b
          (λ x → a (Iso.fun sphere x) ∙ cong H.gap (Iso.ret sphere x)) n d c s }

  abstract
    eight : ((x : π' 13 Y) → Period 8 (π'Gr 12 Y) x) → R.Small → K.Small
    eight b r = K.read (isConnectedSubtr 3 5 fc)
      (extend (R.extend r) (L.extend (b _)))
